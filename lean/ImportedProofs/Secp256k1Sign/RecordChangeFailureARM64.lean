import ImportedProofs.Secp256k1Sign.RecordChangeRescueARM64
import ImportedProofs.Secp256k1Sign.RecordChangeTravelARM64

namespace Discv5.RecordChange.ARM64.Recovery

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Discv5.Copy.ARM64

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
attribute [local irreducible] runDecoded

open Discv5.RecordBuild (stateAt)

structure Failed (s t : State) (x : Input) (req : Request) (sk : Vector UInt8 32) : Prop where
  ip : t.pc = s.pc + 168
  stack : t.sp = s.sp - 96
  state : root t = rootPtr s
  scratch : buffer t = tmpPtr s
  running : t.status = .Running
  bad : Rejection x req sk (stateAt s.mem (rootPtr s))
    (window t.mem.read8 (buffer t)) (window t.mem.read8 (root t))

variable {initial s t u v : State} {x : Input} {req : Request} {sk other : Vector UInt8 32}
    {keep : Address → Prop}

theorem failed_setter {ep : Bool}
    (h : Progress initial.pc ep s v x req sk (stateAt initial.mem (rootPtr initial))
      (window s.mem.read8 (tmpPtr initial)))
    (start : AfterSave initial s x req sk)
    (frame : Retained keep s.mem.read8 v.mem.read8)
    (saved : covers keep (tmpPtr initial) 1544)
    (off : ∀ q, keep q → ∀ j : Fin 8, q ≠ rootPtr initial + 104 + BitVec.ofNat 64 j.val)
    (fullTable : full x req.writes = true) :
    Failed initial (afterSetter ep v) x req sk := by
  rcases h.route start frame saved off with ⟨room,_⟩ | ⟨_,pc,_,bad⟩
  · simp [room] at fullTable
  obtain ⟨sp,_,ptr,active,_⟩ := h
  exact ⟨pc,sp.trans start.regs.2.1,ptr.root.trans start.regs.2.2.2.2.1,
    ptr.tmp.trans start.regs.2.2.2.2.2,active,bad⟩

theorem Failed.grant (h : Failed s t x req sk)
    (a : Loan s) (resident : Resident keep s.mem t.mem) :
    Grant s.pc t :=
  a.grant resident h.running h.ip h.stack h.state h.scratch

theorem failed_pair
    {key alt : Fn} (used : Nat) (eq : SameCall s u)
    (left : Failed s t x req sk) (right : Failed u v x req other)
    (a : Grant s.pc t)
    (b : Grant u.pc v)
    (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList)
    (altVal : alt.val = ofBytesBE other.toList) :
    ∃ y z tr, Restored s.pc t y tr ∧ Restored u.pc v z tr ∧
      Outcome x req sk key (stateAt s.mem (rootPtr s)) (window y.mem.read8 (rootPtr s)) used none ∧
      Outcome x req other alt (stateAt u.mem (rootPtr u)) (window z.mem.read8 (rootPtr u)) used none := by
  have stack : t.sp = v.sp := by
    rw [left.stack,right.stack,eq.stack]
  have scratch : buffer t = buffer v := by rw [left.scratch,right.scratch,tmpPtr,tmpPtr,eq.scratch]
  have rootEq : root t = root v := left.state.trans (eq.root.trans right.state.symm)
  rw [← eq.pc] at b
  obtain ⟨y,z,tr,one,two⟩ := restore_pair a b stack scratch rootEq
  rw [eq.pc] at two
  refine ⟨y,z,tr,one,two,?_,?_⟩
  · have outcome := one.finish (used := used) ordered val (fun _ _ => rfl) left.bad
    rw [left.state] at outcome
    exact outcome
  · have outcome := two.finish (used := used) ordered altVal (fun _ _ => rfl) right.bad
    rw [right.state] at outcome
    exact outcome

end Discv5.RecordChange.ARM64.Recovery
