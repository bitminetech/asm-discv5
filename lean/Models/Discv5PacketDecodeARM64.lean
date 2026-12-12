import Arm64.Trusted.ISA.Semantics

namespace Discv5.PacketDecode.ARM64

open Arm64

abbrev Addr := BitVec 64

structure CallWords where
  copyMasked : BitVec 32
  ctr : BitVec 32
  copyNonce : BitVec 32
  copyIv : BitVec 32
  copyAssociated : BitVec 32
  copyMessageId : BitVec 32
  copyIdNonce : BitVec 32
  loadSequence : BitVec 32
  copyHandshakeId : BitVec 32
  copySignature : BitVec 32
  copyKey : BitVec 32
  copyRecord : BitVec 32

/-- The position-independent image with direct call sites normalized for checking. -/
def objectCalls : CallWords :=
  ⟨0x94000000, 0x94000000, 0x94000000, 0x94000000, 0x94000000, 0x94000000,
   0x94000000, 0x94000000, 0x94000000, 0x94000000, 0x94000000, 0x94000000⟩

def words (calls : CallWords) : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9, 0xa90573fb,
   0xd11043ff, 0xaa0003f3, 0xaa0103f4, 0xaa0203f5, 0xd28000c0, 0xf9400a77, 0xf100feff,
   0x54001163, 0xf11402ff, 0x54001128, 0xf9400676, 0x8b160276, 0xa9402ac9, 0xa9002aa9,
   0xd10042e9, 0xd2803e0a, 0xeb0a013f, 0x9a8a3129, 0xf9000be9, 0xd2804111, 0xf90003f1,
   0xd2800311, 0xf90007f1, 0xf9010fff, 0xd2804111, 0xf90107f1, 0xd2800311, 0xf9010bf1,
   0x910063e0, 0x910042c1, 0xaa0903e2, calls.copyMasked, 0xaa1403e0, 0x910002a1, 0x910003e2,
   0x910823e3, calls.ctr, 0x910883f8, 0xd28000c0, 0x100028d0, 0xb9400309, 0xb940020a,
   0x6b0a013f, 0x54000ce1, 0x79400b09, 0x79400a0a, 0x6b0a013f, 0x54000c61, 0x39401b09,
   0x39401f0a, 0x2a092149, 0x34000be9, 0x39402319, 0xf90012b9, 0x910042a0, 0x91002701,
   0xd2800182, calls.copyNonce, 0xd28000c0, 0x39405709, 0x39405b0a, 0x2a09215a, 0xd1009ee9,
   0xf100073f, 0x54000060, 0xf100c13f, 0x54000a03, 0xeb09035f, 0x540009c8, 0xf107675f,
   0x54000988, 0x91009f49, 0x910842aa, 0xf9000949, 0xd2804311, 0xf9000151, 0xd2800311,
   0xf9000551, 0x9108a2a0, 0x910002a1, 0xd2800202, calls.copyIv, 0xaa1803e1, 0x91005f42,
   calls.copyAssociated, 0x910322aa, 0xf900095f, 0xd2802891, 0xf9000151, 0xd2800311, 0xf9000551,
   0xd28000c0, 0x91005f18, 0xf100033f, 0x54000101, 0xf100835f, 0x54000641, 0x9100a2a0,
   0xaa1803e1, 0xd2800402, calls.copyMessageId, 0x1400002c, 0xf100073f, 0x54000181, 0xf100635f,
   0x54000521, 0x910122a0, 0xaa1803e1, 0xd2800202, calls.copyIdNonce, 0x91004300, 0xd2800101,
   calls.loadSequence, 0xf9002ea0, 0x1400001f, 0xf1000b3f, 0x540003c1, 0xf1020f5f, 0x54000383,
   0x39408309, 0x7101013f, 0x54000321, 0x39408709, 0x7100853f, 0x540002c1, 0xd1020f49,
   0xf104b13f, 0x54000268, 0xf9006ea9, 0x9100a2a0, 0xaa1803e1, 0xd2800402, calls.copyHandshakeId,
   0x910182a0, 0x91008b01, 0xd2800802, calls.copySignature, 0x910282a0, 0x91018b01, 0xd2800422,
   calls.copyKey, 0x910382a0, 0x91020f01, 0xf9406ea2, calls.copyRecord, 0xd2800000, 0x911043ff,
   0xa94573fb, 0xa9446bf9, 0xa94363f7, 0xa9425bf5, 0xa94153f3, 0xa8c67bfd, 0xd65f03c0]

def program (base : Addr) (calls : CallWords) : Program :=
  Program.ofWords base (words calls) [] noSyscalls

def protocolOffset : BitVec 64 := 0x5d0

def protocolBytes : List (BitVec 8) := [0x64, 0x69, 0x73, 0x63, 0x76, 0x35]

structure Relocations (base copy ctr loadBE : Addr) (calls : CallWords) : Prop where
  copyMasked : decode calls.copyMasked = some (.bl (copy - (base + 152#64)))
  ctr : decode calls.ctr = some (.bl (ctr - (base + 172#64)))
  copyNonce : decode calls.copyNonce = some (.bl (copy - (base + 256#64)))
  copyIv : decode calls.copyIv = some (.bl (copy - (base + 352#64)))
  copyAssociated : decode calls.copyAssociated = some (.bl (copy - (base + 364#64)))
  copyMessageId : decode calls.copyMessageId = some (.bl (copy - (base + 428#64)))
  copyIdNonce : decode calls.copyIdNonce = some (.bl (copy - (base + 464#64)))
  loadSequence : decode calls.loadSequence = some (.bl (loadBE - (base + 476#64)))
  copyHandshakeId : decode calls.copyHandshakeId = some (.bl (copy - (base + 556#64)))
  copySignature : decode calls.copySignature = some (.bl (copy - (base + 572#64)))
  copyKey : decode calls.copyKey = some (.bl (copy - (base + 588#64)))
  copyRecord : decode calls.copyRecord = some (.bl (copy - (base + 604#64)))

end Discv5.PacketDecode.ARM64
