"""Recompile the organizer's public signing-log declarations without a full Mathlib/VCVio build."""
import sys,tarfile
from screen import ROOT,REV,IMG,PIN,sha
sys.path.insert(0,str(ROOT/'wct'))
from source import decl,get

VCV='25f26bfee60d6700644eb1a69f091091948f15da'
VCV_SHA='81e0c525e833cf4a5688ba93ee9647a22bf83aa75af8600ef30c6f72f2e958ec'
PROJECTION='ShrincsGolfCandidate.V3.Compact2943.Projection'

def section(s,start,end):
    i=s.index(start)
    return s[i:s.index(end,i)].rstrip()+'\n'

def sources():
    vfile=ROOT/'sources/vcvio-25f26bf.tar.gz'
    assert sha(vfile.read_bytes())==VCV_SHA and sha(IMG.read_bytes())==PIN
    with tarfile.open(vfile) as v,tarfile.open(IMG) as t:
        def read(archive,path):return get(archive,path).decode()
        assert VCV in read(t,'lake-manifest.json')
        vs=read(v,'VCVio/OracleComp/OracleSpec.lean');ts=read(v,'VCVio/OracleComp/QueryTracking/Structures.lean')
        ps=read(t,'ShrincsGolf/Parameters.lean');ss=read(t,'ShrincsGolf/Security.lean')
        proj=read(t,'submission/'+PROJECTION.replace('.','/')+'.lean')
    pars={k:decl(ps,k) for k in ('Byte','Bytes','Message','PublicKey','SecretKey','Sizes','LIFETIME')}
    parts={k:decl(vs,k) for k in ('OracleSpec','Domain','Range')}
    parts['ofFn and singletonSpec']=section(vs,'@[reducible, always_inline] def ofFn','instance')
    parts['QueryLog']=section(ts,'@[reducible] def QueryLog','namespace QueryLog')
    parts.update({k:decl(ss,k) for k in ('SigningSpec','SigningLog','Contains','WithinLifetime')})
    params='import Init\nnamespace ShrincsGolf\n'+''.join(pars.values())+'end ShrincsGolf\n'
    sec='import ShrincsGolf.Parameters\nuniverse u v\n'+parts['OracleSpec']+'attribute [implicit_reducible] OracleSpec\nnamespace OracleSpec\nvariable {ι : Type u}\n'
    sec+=''.join(parts[k] for k in ('Domain','Range','ofFn and singletonSpec','QueryLog'))+'end OracleSpec\nnamespace ShrincsGolf\nopen OracleSpec\n'
    sec+=parts['SigningSpec']+parts['SigningLog']+'namespace SigningLog\nvariable {sizes : Sizes}\n'+parts['WithinLifetime']+parts['Contains']+'end SigningLog\nend ShrincsGolf\n'
    upstream={'Sig':decl(proj,'Sig'),'Quotient':decl(proj,'Quotient'),'projectLog and lemmas':section(proj,'def projectLog (','def interaction {')}
    projection='import ShrincsGolf.Security\nnamespace '+PROJECTION+'\nopen ShrincsGolf OracleSpec\nvariable {L S : Sizes}\n'+''.join(upstream.values())+'end '+PROJECTION+'\n'
    return [('ShrincsGolf.Parameters',params),('ShrincsGolf.Security',sec),(PROJECTION,projection)],{
      'golf_revision':REV,'vcvio_revision':VCV,'vcvio_archive_sha256':VCV_SHA,
      'verbatim_fragments_sha256':{k:sha(s.encode()) for k,s in (pars|parts|upstream).items()}}
