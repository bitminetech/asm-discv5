import ImportedProofs.Discv5HandleMessage.Placement
import ImportedProofs.Discv5HandleMessage.ARM64FieldResult

namespace Discv5.HandleMessage.ARM64
open SendMessage (Layout Word)
open Crypto.Baseline (Authority Region)
open Arm64

set_option maxRecDepth 14000
set_option maxHeartbeats 900000

variable {l : Layout} {d : SendMessage.Input} {m : Arm64.Memory} {body : ByteArray}
  {pl : Rlp.Baseline.Placement} {auth : Authority} {s : State}

structure ParserMapping (pl : Rlp.Baseline.Placement) (auth : Authority) (s : State) : Prop where
  loaded : (Rlp.ARM64.program pl.code.base).CodeLoaded s.mem
  codeSize : pl.code.bytes = Rlp.ARM64.imageBytes
  stack : pl.stack.bytes = 0
  link : pl.callerLink.bytes = 0
  readable : ∀ addr, auth.readable addr → s.mem.canRead addr 1 = true
  writable : ∀ addr, auth.writable addr → s.mem.canWrite addr 1 = true

theorem parser_entry (v : l.Valid d) (size : RLPDecode.Site.admits .message body)
    (space : DecoderSpace l pl auth) (mapping : ParserMapping pl auth s)
    (data : Prepared l m body s.mem.read8)
    (status : s.status = .Running)
    (pc : s.pc = (Rlp.ARM64.nativeEntry .decode).address pl.code.base)
    (src : s.readReg64 (.gpr 0) = (encodedArea l).base)
    (dst : s.readReg64 (.gpr 1) = (OnPong.itemsArea l).base)
    (sp : s.sp = pl.stack.base) (aligned : s.spAligned = true)
    (lr : s.readReg64 .x30 = pl.returnAddress) :
    Rlp.Baseline.Entry Rlp.ARM64.target .decode (decoder l body size).call pl auth s := by
  refine ⟨rfl,data.valid v size,space.valid v size,mapping.stack,status,mapping.loaded,
    mapping.codeSize,pc,?_,?_,aligned,lr,mapping.link,mapping.readable,mapping.writable⟩
  · rintro ⟨k,hk⟩
    change k < 2 at hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact src
    · exact dst
  · rw [mapping.stack]
    exact sp.trans (BitVec.add_zero _).symm

end Discv5.HandleMessage.ARM64
