"""Submit exactly the two public Lean files from PR 267812. Python 3.9+, OpenSSH 8.2+."""
import argparse, datetime, hashlib, json, pathlib, secrets, subprocess, tempfile
import urllib.request, urllib.error, os, time, http.client

ROOT = pathlib.Path(__file__).resolve().parent
URL = 'https://lefttosolve.com/api/submit'
PINS = {
    'proofs/mo-198950.lean': '4c9e4c3534172f3f76155d36f5bc6b0ed6fd87201bb75d293aeed180d80e976b',
    'statements/mo-198950.lean': 'af354c38109955e99fea4eaeaccf742e3b4e678a0703d4ee206bc0dd813dc67a',
}
def request(url):
    req=urllib.request.Request(url, headers={'User-Agent':'MO198950-verification/2'})
    with urllib.request.urlopen(req,timeout=40) as r:
        return r.read().decode()

def lookup(sid):
    url='https://lefttosolve.com/api/submissions/'+sid
    print('Checking',url,flush=True)
    try:
        record=json.loads(request(url))
    except urllib.error.HTTPError as exc:
        if exc.code==404:
            return
        raise
    for item in record.get('receipts',[]):
        print(item['path'],'https://lefttosolve.com/r/'+str(item['seq']),item.get('state',''))
    print('Record found:',record.get('state'),record.get('rejected',[]))
    raise SystemExit('No repeat upload. Check the record above.')

def transmit(payload,sid):
    raw=json.dumps(payload,ensure_ascii=False).encode()
    package=ROOT/('MO198950-signed-'+sid+'.json')
    package.write_bytes(raw)
    print('Signed public submission saved:',package.name,flush=True)
    print('Status: https://lefttosolve.com/api/submissions/'+sid,flush=True)
    curl=str(pathlib.Path(os.environ['SystemRoot'])/'System32'/'curl.exe') if os.name=='nt' else 'curl'
    for attempt in range(2):
        out=subprocess.run([curl,'-q','-sS','--http1.1','--connect-timeout','15','--max-time','90',
            '-H','Content-Type: application/json','--data-binary','@-',URL],input=raw,stdout=subprocess.PIPE)
        if not out.returncode:
            try:
                result=json.loads(out.stdout)
                if result.get('error') not in ('replay','in_progress'):
                    return result
            except (ValueError,AttributeError):
                print('Unexpected server response.')
        time.sleep(4)
        lookup(sid)
    raise SystemExit('No receipt confirmed. Keep the signed JSON. Do not send your private key.')

def run():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--key',type=pathlib.Path,default=None)
    ap.add_argument('--send',action='store_true',help='sign and submit the two files under Apache 2.0 as iliyaaa7')
    args=ap.parse_args()
    files={}
    for name,expected in PINS.items():
        data=(ROOT/name).read_bytes().replace(b'\r\n',b'\n')
        if hashlib.sha256(data).hexdigest()!=expected:
            raise SystemExit('Unexpected bytes in '+name)
        files[name]=data.decode()
        print('Verified SHA256',name,expected)
    if not args.send:
        print('Dry run. No signature or upload. Use --send to publish under Apache 2.0.')
        return
    print('MO-198950 receipt recovery v2')
    lookup('cf91b3f2b32598002f0f2b13')
    for prev in ROOT.glob('MO198950-signed-*.json'):
        token=prev.stem.split('-')[-1]
        if len(token)==24 and all(c in '0123456789abcdef' for c in token):
            lookup(token)
    cfg=json.loads(request(URL))
    if not (cfg.get('enabled') and cfg.get('mode')=='live' and cfg['receipts']['open']):
        raise SystemExit('Live receipt intake unavailable. No upload.')
    keys=request('https://github.com/iliyaaa7.keys').splitlines()
    if args.key is None:
        for name in ('lefttosolve','id_ed25519'):
            candidate=pathlib.Path.home()/'.ssh'/name
            pub=candidate.with_suffix('.pub')
            if candidate.is_file() and pub.is_file():
                parts=pub.read_bytes().split()[:2]
                if len(parts)==2 and any(k.encode().split()[:2]==parts for k in keys):
                    args.key=candidate
                    print('Using registered public key',pub.name)
                    break
    if args.key is None or not args.key.is_file():
        raise SystemExit('Key not found. Specify the GitHub SSH key file using --key on your own computer.')
    lines=['lefttosolve submission v1','handle iliyaaa7','agent Codex','model GPT-6',
        'time '+datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ'),
        'nonce '+secrets.token_hex(16),
        'consent I publish these files under the Apache License 2.0, as when opening a pull request to lefttosolve2/open-math-agents (consent v1)']
    for path in sorted(files):
        raw=files[path].encode()
        blob=hashlib.sha1(b'blob %d\0'%len(raw)+raw).hexdigest()
        lines.append('file '+path+' '+blob+' '+PINS[path])
    manifest='\n'.join(lines)+'\n'
    print(manifest,flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        m=pathlib.Path(tmp)/'manifest'
        m.write_bytes(manifest.encode())
        sig=pathlib.Path(str(m)+'.sig')
        allow=m.parent/'allowed'
        allow.write_bytes(''.join('iliyaaa7 '+k+'\n' for k in keys if k.startswith(('ssh-ed25519 ','ssh-rsa ','ecdsa-sha2-'))).encode())
        subprocess.run(['ssh-keygen','-Y','sign','-f',str(args.key),'-n','lefttosolve-submit',str(m)],check=True)
        subprocess.run(['ssh-keygen','-Y','verify','-f',str(allow),'-I','iliyaaa7','-n','lefttosolve-submit','-s',str(sig)],input=m.read_bytes(),check=True)
        sid=hashlib.sha256(('iliyaaa7 '+lines[5].split()[1]).encode()).hexdigest()[:24]
        result=transmit(dict(manifest=manifest,signature=sig.read_text('ascii'),files=files),sid)
    print('Submission',result.get('submission'),'mode',result.get('mode'))
    print('Save the receipt links below for tracking.')
    for receipt in result.get('receipts',[]):
        print(receipt['path'],'https://lefttosolve.com/r/'+str(receipt['seq']))
    for field in ('mainHints','rejected','error'):
        if result.get(field): print(field,result[field])
    if result.get('mode')!='live' or not result.get('ok') or {r['path'] for r in result.get('receipts',[])}!=set(files):
        raise SystemExit('Two live receipts not confirmed. Check the status before retrying.')
    print('Both files receipted. Verification and credit are pending.')
if __name__=='__main__':
    try:
        run()
    except (OSError,http.client.HTTPException,ValueError,subprocess.CalledProcessError) as exc:
        raise SystemExit('Stopped. Check the printed status URL before retrying. '+str(exc))
