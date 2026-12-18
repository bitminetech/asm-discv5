import ImportedProofs.Discv5HandleMessage.ARM64Shield
import ImportedProofs.Discv5HandleMessage.ARM64Resume

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 340000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open PacketEncode.ARM64 (fixedRegs)
variable {code : Address → Prop} {d : SendMessage.Input} {t : State}
  {dst src : Word} {n : Nat} {k : Site} {base : Address}

theorem transfer_frame {xs : List Copy.ARM64.Observation}
    (free : ∀ q, code q → ¬l.scratch.Contains q)
    (ranges : Ranges l dst src n)
    (path : Transferred l code dst src n (moveCall base k s) t xs) :
    Shield code s.mem t.mem ∧ fixedRegs t = fixedRegs s := by
  have stable := Shield.transfer free ranges path.2.2.2.2.1
  have fixed := path.2.2.2.1.fixed
  exact ⟨stable,fixed⟩

theorem body_frame_setup (body : ByteArray) (offset : Nat) (tag : UInt8)
    (v : l.Valid d) (free : ∀ q, code q → ¬l.scratch.Contains q) :
    let b := beginState base (body.size+1) offset tag s
    let u := fillState base (encodedArea l).base (BitVec.ofNat 64 body.size) b
    Shield code s.mem u.mem ∧ fixedRegs u = fixedRegs s := by
  let b := beginState base (body.size+1) offset tag s
  let u := fillState base (encodedArea l).base (BitVec.ofNat 64 body.size) b
  have safe := fill_shield (base := base) (s := b) v free (BitVec.ofNat 64 body.size)
  refine ⟨safe,?_⟩
  rfl

theorem id_frame_setup (id : ByteArray) (q : Word)
    (v : l.Valid d) (free : ∀ q, code q → ¬l.scratch.Contains q) :
    let b := blankState base l.scratch.base (BitVec.ofNat 64 id.size) s
    let u := addressState base (OnPong.start s.mem q) b
    Shield code s.mem u.mem ∧ fixedRegs u = fixedRegs s := by
  let b := blankState base l.scratch.base (BitVec.ofNat 64 id.size) s
  let u := addressState base (OnPong.start s.mem q) b
  have safe := blank_shield (base := base) (s := s) v free (BitVec.ofNat 64 id.size)
  refine ⟨safe,?_⟩
  rfl

end Discv5.HandleMessage.ARM64
