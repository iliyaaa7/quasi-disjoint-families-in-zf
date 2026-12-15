"""Submit exactly the two public Lean files from PR 267812. Python 3.9+, OpenSSH 8.2+."""
import argparse, datetime, hashlib, json, pathlib, secrets, subprocess, tempfile
import urllib.request, urllib.error

ROOT = pathlib.Path(__file__).resolve().parent
URL = 'https://lefttosolve.com/api/submit'
PINS = {
    'proofs/mo-198950.lean': '4c9e4c3534172f3f76155d36f5bc6b0ed6fd87201bb75d293aeed180d80e976b',
    'statements/mo-198950.lean': 'af354c38109955e99fea4eaeaccf742e3b4e678a0703d4ee206bc0dd813dc67a',
}
def request(url, payload=None):
    req = urllib.request.Request(url, headers={'User-Agent':'MO198950-verification/1'})
    if payload is not None:
        req.add_header('Content-Type','application/json')
        req.data = json.dumps(payload,ensure_ascii=False).encode()
    try:
        with urllib.request.urlopen(req,timeout=120) as r:
            return r.read().decode()
    except urllib.error.HTTPError as exc:
        raise SystemExit('HTTP %s %s' % (exc.code,exc.read(450).decode(errors='replace')))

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
        result=json.loads(request(URL,dict(manifest=manifest,signature=sig.read_text('ascii'),files=files)))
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
    run()
