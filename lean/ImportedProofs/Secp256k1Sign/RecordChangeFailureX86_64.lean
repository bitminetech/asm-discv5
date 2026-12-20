import ImportedProofs.Secp256k1Sign.RecordChangeRescueX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeTravelX86_64

namespace Discv5.RecordChange.X86_64.Recovery

open X86
open Crypto.X86_64 (byteView_read64 read64_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory pushedMemory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.Copy.X86_64

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
attribute [local irreducible] execute


open Crypto.Poly1305.X86_64 (move_effect)

open Crypto.X86_64 (byteView)
open Discv5.RecordBuild (stateAt)

theorem entry_forward {s t v : Cpu} {x : Input} {g : Grants} {e sk snapshot tr}
    (h : EntryRound g s t v x e sk snapshot tr)
    (normal : canonical (s.rip + 96) = true) (target : canonical (s.rip + 132) = true) :
    (afterSetter false v).flags.df = false := by
  have same := (_root_.X86_64.discv5_entry_set.equal.effects g _ _ _ h.entered.entry h.run).1
  have dir := same.trans h.entered.entry.directionClear
  exact (choose false h.returned.pc h.returned.live normal target h.decision
    (fun _ _ => rfl)).2.2.2.1.trans dir

theorem endpoint_forward {s t v : Cpu} {x : Input} {g : Grants} {req sk snapshot tr}
    (h : EndpointRound g s t v x req sk snapshot tr)
    (normal : canonical (s.rip + 96) = true) (target : canonical (s.rip + 132) = true) :
    (afterSetter true v).flags.df = false := by
  have same := (_root_.X86_64.discv5_set_endpoint.equal.abi g _ _ _ h.entered.entry h.run).2.2.2.2
  have df : v.flags.df = (toEndpoint t).flags.df := congrArg (fun a => a.2.2.2.2.2.1) same
  exact (choose true h.returned.pc h.returned.live normal target h.decision
    (fun _ _ => rfl)).2.2.2.1.trans (df.trans h.entered.entry.directionClear)

structure Failed (s t : Cpu) (x : Input) (req : Request) (sk : Vector UInt8 32) : Prop where
  ip : t.rip = s.rip + 132
  stack : t.regs.rsp = s.regs.rsp - 56
  state : root t = rootPtr s
  scratch : buffer t = tmpPtr s
  running : t.ms = none
  direction : t.flags.df = false
  bad : Rejection x req sk (stateAt (byteView s.mem) (rootPtr s))
    (window t.mem.read (buffer t)) (window t.mem.read (root t))

variable {initial s t u v : Cpu} {x : Input} {req : Request} {sk other : Vector UInt8 32}
    {keep : Address → Prop}

theorem failed_setter {ep : Bool}
    (h : Progress initial.rip ep s v x req sk (stateAt (byteView initial.mem) (rootPtr initial))
      (window s.mem.read (tmpPtr initial)))
    (start : AfterSave initial s x req sk)
    (frame : Retained keep s.mem.read v.mem.read)
    (saved : covers keep (tmpPtr initial) 1544)
    (off : ∀ q, keep q → 8 ≤ (q - (rootPtr initial + 104)).toNat)
    (push : ∀ q, keep q → 8 ≤ (q - (initial.regs.rsp - 56 - 8)).toNat)
    (df : (afterSetter ep v).flags.df = false)
    (fullTable : full x req.writes = true) :
    Failed initial (afterSetter ep v) x req sk := by
  rcases h.route start frame saved off push with ⟨room,_⟩ | ⟨_,pc,_,bad⟩
  · simp [room] at fullTable
  obtain ⟨sp,_,ptr,active,_⟩ := h
  exact ⟨pc,sp.trans start.stack,ptr.root.trans start.regs.2.2.2.2.1,
    ptr.tmp.trans start.regs.2.2.2.2.2,active,df,bad⟩

theorem Failed.grant {g : Grants} (h : Failed s t x req sk)
    (a : Loan g s) (frame : Retained keep s.mem.read t.mem.read)
    (span : covers keep (copyPC s) Copy.Image.x86_64.length) :
    Grant g s.rip t :=
  a.grant frame span h.running h.direction h.ip h.stack h.state h.scratch

theorem failed_pair {g k : Grants}
    {key alt : Fn} (used : Nat) (eq : SameCall s u)
    (left : Failed s t x req sk) (right : Failed u v x req other)
    (a : Grant g s.rip t)
    (b : Grant k u.rip v)
    (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList)
    (altVal : alt.val = ofBytesBE other.toList) :
    ∃ y z tr, Restored s.rip t y tr ∧ Restored u.rip v z tr ∧
      Outcome x req sk key (stateAt (byteView s.mem) (rootPtr s)) (window y.mem.read (rootPtr s)) used none ∧
      Outcome x req other alt (stateAt (byteView u.mem) (rootPtr u)) (window z.mem.read (rootPtr u)) used none := by
  have stack : t.regs.rsp = v.regs.rsp := by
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

end Discv5.RecordChange.X86_64.Recovery
