/* Independent test interpreter for the RV64IM subset emitted by this build.
 * Unsupported instructions are errors; this program is not the organizer's interpreter. */
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <inttypes.h>
#include <openssl/sha.h>
#include <openssl/evp.h>
typedef uint64_t U;
typedef uint32_t W;
static const U memsz=1u<<24, limit=1ull<<36;
static unsigned char *mem,*code;
static U regv[32], pc=4096,budget,calls,blocks,steps,muls,divrems,code_n;
static const char *oracle="sha256";
static EVP_MD_CTX *transcript;
static int watch_handoff;
static unsigned handoff_word=197;
static char ram_hash[65], regs_hash[65], query_hash[65];
static void hex32(const unsigned char *b,char *out){
    for(unsigned i=0;i<32;i++)sprintf(out+2*i,"%02x",b[i]);
}

static void stop(const char *msg){fprintf(stderr,"runner: %s at pc=%" PRIu64 "\n",msg,pc);exit(2);}
static unsigned char *readfile(const char *p,U *n){
    FILE *f=fopen(p,"rb");if(!f)stop("cannot open input");
    if(fseek(f,0,SEEK_END))stop("seek");long len=ftell(f);if(len<0)stop("size");
    rewind(f);*n=(U)len;
    unsigned char *r=malloc(len+1);if(!r || fread(r,1,len,f)!=(size_t)len)stop("read");
    fclose(f);return r;
}
static inline U ext(U v,unsigned k){return (v^(1ull<<(k-1)))-(1ull<<(k-1));}
static inline U get(U addr,unsigned width){
    if(addr>memsz-width || (addr&(width-1)))stop("invalid load");
    U v=0;memcpy(&v,mem+addr,width);return v;
}
static inline void put(U addr,unsigned width,U v){
    if(addr>memsz-width || (addr&(width-1)))stop("invalid store");
    memcpy(mem+addr,&v,width);
}
static U execute(void){
    for(;;){
        if(budget>=limit)stop("termination ceiling");
        if(pc<4096 || pc-4096>=code_n || (pc&3))stop("invalid fetch");
        if(watch_handoff && pc==4096+handoff_word*4 && ram_hash[0]==0){
            unsigned char d[32];SHA256(mem,memsz,d);hex32(d,ram_hash);SHA256((const unsigned char *)regv,sizeof(regv),d);hex32(d,regs_hash);
        }
        W x;memcpy(&x,code+(pc-4096),4);
        unsigned op=x&127,f=(x>>12)&7,f7=x>>25,rd=x>>7&31;
        U a=regv[x>>15&31],b=regv[x>>20&31],imm=ext(x>>20,12),next=pc+4,v=0,charge=1;
        int write=1; steps++;
        switch(op){
        case 0x37:v=ext(x&0xfffff000,32);break;
        case 0x17:v=pc+ext(x&0xfffff000,32);break;
        case 0x6f:v=pc+4;next=pc+ext(((x>>31)<<20)|(x&0xff000)|(((x>>20)&1)<<11)|(((x>>21)&1023)<<1),21);break;
        case 0x67:if(f)stop("jalr");v=pc+4;next=(a+imm)&~1ull;break;
        case 0x63:{
            U off=ext(((x>>31)<<12)|(((x>>7)&1)<<11)|(((x>>25)&63)<<5)|(((x>>8)&15)<<1),13);
            int take;
            switch(f){case 0:take=a==b;break;case 1:take=a!=b;break;
            case 4:take=(int64_t)a<(int64_t)b;break;case 5:take=(int64_t)a>=(int64_t)b;break;
            case 6:take=a<b;break;case 7:take=a>=b;break;default:stop("branch");take=0;}
            if(take)next=pc+off;write=0;break;}
        case 0x03:
            if(f==7)stop("load");v=get(a+imm,1u<<(f&3));
            if(f<3)v=ext(v,8u<<f);break;
        case 0x23:
            if(f>3)stop("store");put(a+ext(((x>>25)<<5)|((x>>7)&31),12),1u<<f,b);write=0;break;
        case 0x13:case 0x1b:{
            int word=op==0x1b;unsigned sh=(x>>20)&(word?31:63);
            if(word && f!=0 && f!=1 && f!=5)stop("opimm32");
            switch(f){case 0:v=a+imm;break;
            case 1:if((x>>(word?25:26))!=0)stop("slli");v=a<<sh;break;
            case 2:v=(int64_t)a<(int64_t)imm;break;case 3:v=a<imm;break;case 4:v=a^imm;break;
            case 5:
                if((x>>(word?25:26))==(word?0x20:0x10))
                    v=word?(U)((int32_t)a>>sh):(U)((int64_t)a>>sh);
                else if((x>>(word?25:26))==0) v=word?((uint32_t)a>>sh):(a>>sh);
                else stop("shift right");break;
            case 6:v=a|imm;break;case 7:v=a&imm;break;}
            if(word)v=ext((W)v,32);break;}
        case 0x33:case 0x3b:{
            int word=op==0x3b;unsigned sh=b&(word?31:63);
            if(f7==1){
                if(f==0){v=a*b;muls++;}
                else if(!word && f==5){v=b?a/b:UINT64_MAX;divrems++;}
                else if(!word && f==7){v=b?a%b:a;divrems++;}
                else stop("unimplemented M instruction");
                charge=4;
            }else if(f7==32){
                if(f==0)v=a-b;else if(f==5)v=word?(U)((int32_t)a>>sh):(U)((int64_t)a>>sh);
                else stop("sub/sra");
            }else if(f7==0){
                if(word && f!=0 && f!=1 && f!=5)stop("op32");
                switch(f){case 0:v=a+b;break;case 1:v=a<<sh;break;case 2:v=(int64_t)a<(int64_t)b;break;
                case 3:v=a<b;break;case 4:v=a^b;break;case 5:v=word?((W)a>>sh):(a>>sh);break;
                case 6:v=a|b;break;case 7:v=a&b;break;}
            }else stop("unsupported arithmetic");
            if(word)v=ext((W)v,32);break;}
        case 0x73:
            if(x!=0x73)stop("system");
            if(regv[5]==1){budget+=1;return regv[10];}
            if(regv[5]!=0)stop("unrecognized ECALL");
            {U src=regv[10],len=regv[11],dest=regv[12];unsigned char digest[32];
             if(!len || len>memsz || (len&63) || (src&7) || (dest&7) || src>memsz-len || dest>memsz-32)stop("HASH arguments");
             if(transcript){
                 unsigned char sz[4];for(unsigned j=0;j<4;j++)sz[j]=(unsigned char)(len>>(8*j));
                 if(!EVP_DigestUpdate(transcript,sz,4)||!EVP_DigestUpdate(transcript,mem+src,len))stop("transcript");
             }
             if(!strcmp(oracle,"sha256")) { if(!SHA256(mem+src,(size_t)len,digest))stop("SHA256"); }
             else if(!strcmp(oracle,"zero"))memset(digest,0,32);
             else if(!strcmp(oracle,"ones"))memset(digest,255,32);
             else if(!strcmp(oracle,"last")||!strcmp(oracle,"multiple")){
                 int many=!strcmp(oracle,"multiple");memset(digest,0,32);
                 unsigned tag=mem[src];
                 if(tag==2){unsigned idx=mem[src+8]&31;
                     if(idx!=31 && !(many && idx==1))memset(digest,255,32);}
                 if(tag==7){unsigned idx=mem[src+32]&63;
                     if(idx==63 || (many && idx==2)){U word=0;
                         for(unsigned j=0;j<10;j++)word|=(U)33<<(6*j);
                         for(unsigned j=0;j<16;j++)digest[j]=(unsigned char)(word>>(8*(j&7)));}}
             }
             else if(!strcmp(oracle,"powlast") || !strcmp(oracle,"powmany")){
                 int many=!strcmp(oracle,"powmany");memset(digest,0,32);
                 unsigned tag=mem[src];if(tag==2){unsigned idx=mem[src+4]&31;
                     if(idx!=31 && !(many && idx==1))memset(digest,255,32);}
                 if(tag==7){U word=0;for(unsigned j=0;j<10;j++)word|=(U)33<<(6*j);
                     for(unsigned j=0;j<16;j++)digest[j]=(unsigned char)(word>>(8*(j&7)));}
             }
             else if(!strncmp(oracle,"win42",5)){
                 int many=!strcmp(oracle,"win42many"), last=!strcmp(oracle,"win42last");
                 unsigned tag=mem[src], lane=tag==3?0:1+(mem[src+1]&15);
                 int miss=strlen(oracle)==10 && !strncmp(oracle,"win42miss",9)
                     && oracle[9]>='0' && oracle[9]<='5';
                 if(!many && !last && !miss)stop("unknown window oracle");
                 memset(digest,0,32);
                 if(tag==3 || tag==4){
                     unsigned low=mem[src+(tag==3?4:3)]&7;
                     if((miss && lane==(unsigned)(oracle[9]-'0')) ||
                          (low!=7 && !(many && low==1)))memset(digest,255,32);
                     else if(tag==4){
                         for(unsigned k=0;k<2;k++){U value=0;
                             for(int j=9;j>=0;j--)value=value*72+(k && j>=5?24:25);
                             memcpy(digest+8*k,&value,8);
                         }
                     }
                 }
             }
             else stop("oracle unknown");
             memcpy(mem+dest,digest,32);calls++;blocks+=len/64;charge=130*(len/64);write=0;break;}
        default:stop("instruction outside implemented subset");
        }
        if(write && rd)regv[rd]=v;
        budget+=charge;pc=next;
    }
}
int main(int argc,char **argv){
    if(argc!=7 && argc!=8){fputs("runner MODE CODE DATA INPUT OUTPUT ORACLE [baseline5712|w2base|packed4241|w2abase|sparse4226|wct3599|wct3598|wct3550|rank3549|rankpack-test|wct3453|rank3452|pack42-test|window3450|win42-pack|a39|joint39|joint39-pack|joint39-fail]\n",stderr);return 2;}
    U dn,n;code=readfile(argv[2],&code_n);unsigned char *data=readfile(argv[3],&dn),*in=readfile(argv[4],&n);
    if(!code_n || code_n%4 || code_n+dn>=(1u<<20))stop("image size");
    const U base=(memsz-dn)&~15ull;mem=calloc(1,memsz);if(!mem)stop("arena");memcpy(mem+base,data,dn);regv[2]=base;
    int mode=!strcmp(argv[1],"keygen")?0:!strcmp(argv[1],"sign")?1:!strcmp(argv[1],"verify")?2:-1;
    int old=argc==8 && !strcmp(argv[7],"baseline5712");
    int w2=argc==8 && (!strcmp(argv[7],"w2base") || !strcmp(argv[7],"packed4241"));
    int modern=argc==8 && (!strcmp(argv[7],"w2abase") || !strcmp(argv[7],"sparse4226"));
    int packtest=argc==8 && !strcmp(argv[7],"rankpack-test");
    int win42=argc==8 && (!strcmp(argv[7],"window3450") || !strcmp(argv[7],"win42-pack"));
    int pack42=argc==8 && (!strcmp(argv[7],"pack42-test") || !strcmp(argv[7],"win42-pack"));
    int rank42=win42 || pack42 || (argc==8 && (!strcmp(argv[7],"wct3453") || !strcmp(argv[7],"rank3452")));
    int rank43=packtest || (argc==8 && (!strcmp(argv[7],"wct3550") || !strcmp(argv[7],"rank3549")));
    int wct=rank42 || rank43 || (argc==8 && (!strcmp(argv[7],"wct3599") || !strcmp(argv[7],"wct3598")));
    int jointpack=argc==8 && (!strcmp(argv[7],"joint39-pack") || !strcmp(argv[7],"joint39-fail"));
    int big=jointpack || (argc==8 && (!strcmp(argv[7],"a39") || !strcmp(argv[7],"joint39")));
    if(argc==8 && !old && !w2 && !modern && !wct && !big)stop("unknown ABI");
    U sk=old?128:544,pk=old?160:576,msg=old?192:512,sig=old?224:640,sz=old?5712:5232;
    if(w2){sk=32;pk=64;msg=0;sig=128;sz=!strcmp(argv[7],"w2base")?4243:4241;}
    if(modern){sk=32;pk=64;msg=0;sig=128;sz=!strcmp(argv[7],"w2abase")?4228:4226;}
    if(wct){sk=0;pk=32;msg=48;sig=80;sz=!strcmp(argv[7],"wct3599")?3599:3598;handoff_word=1;}
    if(rank43)sz=!strcmp(argv[7],"wct3550")?3550:3549;
    if(rank42)sz=!strcmp(argv[7],"wct3453")?3453:3452;
    if(win42)sz=3450;
    if(big){sk=32;pk=64;msg=0;sig=2048;sz=!strcmp(argv[7],"a39")?3312:3311;handoff_word=1;}
    if(mode<0 || (jointpack ? (mode!=1 || n!=3312) : (packtest || pack42) ? (mode!=1 || n!=(pack42?3453:3550)) : n!=(mode==0?32:mode==1?64:16+32+sz)))stop("bad mode or input length");
    if(jointpack){memcpy(mem+sig,in,n);pc=4096+126*4;regv[5]=1;regv[10]=!strcmp(argv[7],"joint39-fail");}
    else if(packtest || pack42){memcpy(mem+sig,in,n);pc=4096+(pack42?208:177)*4;regv[5]=1;regv[10]=0;}
    else if(mode<2){memcpy(mem+sk,in,32);if(mode==1)memcpy(mem+msg,in+32,32);}
    else{memcpy(mem+pk,in,16);memcpy(mem+msg,in+16,32);memcpy(mem+sig,in+48,sz);}
    oracle=argv[6];
    watch_handoff=(w2 || modern || wct || big) && mode==2;
    if(watch_handoff || modern || wct || big){transcript=EVP_MD_CTX_new();if(!transcript||!EVP_DigestInit_ex(transcript,EVP_sha256(),NULL))stop("hash init");}
    U verdict=execute();if(budget>=limit)stop("strict cycle limit");
    FILE *f=fopen(argv[5],"wb");if(!f)stop("output");size_t wanted=mode==0?16:mode==1?sz:0;
    if(fwrite(mem+(mode==0?pk:sig),1,wanted,f)!=wanted||fclose(f))stop("write");
    if(transcript){unsigned char d[32];unsigned int length=0;
        if(!EVP_DigestFinal_ex(transcript,d,&length)||length!=32)stop("trace finish");
        hex32(d,query_hash);EVP_MD_CTX_free(transcript);}
    if(rank42 || big)printf("{\"divrem_instructions\":%" PRIu64 ",",divrems);else putchar('{');
    printf("\"mode\":\"%s\",\"exit\":%" PRIu64 ",\"cycles\":%" PRIu64 ",\"compressions\":%" PRIu64
           ",\"calls\":%" PRIu64 ",\"instructions_including_ecalls\":%" PRIu64 ",\"mul_instructions\":%" PRIu64 ",\"ordered_query_sha256\":\"%s\",\"handoff_ram_sha256\":\"%s\",\"handoff_regs_sha256\":\"%s\"}\n",
           argv[1],verdict,budget,blocks,calls,steps,muls,query_hash,ram_hash,regs_hash);
    return 0;
}
