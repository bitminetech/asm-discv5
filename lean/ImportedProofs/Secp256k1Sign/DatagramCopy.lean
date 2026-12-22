import ImportedProofs.Secp256k1Sign.DatagramInput

namespace Discv5.OnDatagram

/-- Public ABI values at either byte-copy call. -/
structure CopySite where
  pc : Word
  back : Word
  stack : Word
  dst : Word
  src : Word
  bytes : Nat

def Buffers.fromSite (b : Buffers) (target returnPC stack : Word) : CopySite :=
  ⟨target,returnPC,stack,b.scratch+32,b.event+16,32⟩

def Buffers.dataSite (b : Buffers) (target returnPC stack : Word) (size : Nat) : CopySite :=
  ⟨target,returnPC,stack,b.scratch+8104,b.event+56,size⟩

def CopySite.Written (site : CopySite) (physical : Word → Word)
    (before after : RecordBuild.Change.ReadByte) :=
  OnWhoareyou.Copied physical before after site.dst site.src site.bytes

end Discv5.OnDatagram
