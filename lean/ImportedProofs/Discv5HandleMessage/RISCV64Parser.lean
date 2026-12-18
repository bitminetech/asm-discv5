import ImportedProofs.Discv5HandleMessage.Placement
import ImportedProofs.Discv5HandleMessage.RISCV64FieldResult

namespace Discv5.HandleMessage.RISCV64
open SendMessage (Layout Word)
open Crypto.Baseline (Authority Region)
open Crypto.RISCV64 (CPU)
open Rlp.RISCV64 (Routine LinkedImage)

set_option maxRecDepth 14000
set_option maxHeartbeats 900000

variable {l : Layout} {d : SendMessage.Input} {m : Arm64.Memory} {body : ByteArray}
  {pl : Rlp.Baseline.Placement} {auth : Authority} {s : CPU}

structure ParserMapping (pl : Rlp.Baseline.Placement) (auth : Authority) (s : CPU) : Prop where
  stack : pl.stack.bytes = 0
  link : pl.callerLink.bytes = 0
  linkAligned : pl.returnAddress.toNat % 2 = 0
  baseAligned : pl.code.base.toNat % 4 = 0
  image : LinkedImage pl.code.base s
  executableOwned : ∀ j < Crypto.Keccak256.byteLength Routine.decode.instructions + 2,
    pl.code.Contains (Routine.decode.address pl.code.base + BitVec.ofNat 64 j)
  readable : ∀ addr, auth.readable addr → s.mem.canRead addr 1 = true
  writable : ∀ addr, auth.writable addr → s.mem.canWrite addr 1 = true

theorem parser_entry (v : l.Valid d) (size : RLPDecode.Site.admits .message body)
    (space : DecoderSpace l pl auth) (mapping : ParserMapping pl auth s)
    (data : Prepared l m body s.mem.read8)
    (pc : s.pc = Routine.decode.address pl.code.base)
    (src : s.reg 10#5 = (encodedArea l).base)
    (dst : s.reg 11#5 = (OnPong.itemsArea l).base)
    (sp : s.reg 2#5 = pl.stack.base)
    (aligned : (s.reg 2#5).toNat % 16 = 0)
    (lr : s.reg 1#5 = pl.returnAddress) :
    RLPDecode.RISCV64User.Input (decoder l body size) pl auth s := by
  have ready := data.valid v size
  exact ⟨ready.1,ready.2,space.valid v size,mapping.stack,mapping.link,sp,aligned,src,dst,lr,
    mapping.linkAligned,pc,mapping.baseAligned,mapping.image,mapping.executableOwned,
    fun q _ => mapping.readable q,fun q _ => mapping.writable q⟩

end Discv5.HandleMessage.RISCV64
