import ImportedProofs.Secp256k1Sign.RecordChangeRetain
import ImportedProofs.Secp256k1Sign.StepVisitFetchRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 85000
set_option maxHeartbeats 10000000


open Discv5.Reseed.RISCV64 (SamePermission WrapperFetchPermission)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.RecordBuild.Change (covers)
open Discv5.RecordChange.RISCV64 (projection)

variable {l : LinkLayout} {base : Word} {s t initial : CPU} {P : Word → Prop}
  {b : Stream} {p n total visits : Nat}

structure Run (l : LinkLayout) (base : Word) (s : CPU) (ops : List Operation) (t : CPU) : Prop where
  code : Installed l base s
  path : Fragment l base s ops
  result : execute ops s = t

theorem Run.replay {ops} (h : Run l base s ops t) (data : Ready ops s) :
    (∃ block : List Site, block.length = ops.length ∧ LogicalLocalPath l base s block t) ∧
    Installed l base t := by
  rw [← h.result]
  exact h.path.replay h.code data

theorem resume_fragment (l : LinkLayout) (s : CPU) (base : Word) (pc : s.pc = base+304) :
    Fragment l base s (keyPath (s.reg 10)) := by
  have first := Fragment.atIndex (base := base) l 97 304 (keyTest.map ordinary)
    rfl ⟨fun _ => rfl,⟨fun _ => rfl,trivial⟩⟩ pc
  rw [keyPath]
  split
  next ok =>
    have ip := (key_test s base pc).1
    rw [if_pos ok] at ip
    exact first.extend 100 312 (keyDone.map ordinary) rfl trivial ip
  · exact first

theorem Installed.call (h : Installed l base s) (e : Edge)
    (pc : s.pc = base + BitVec.ofNat 64 (callSite l e).offset) :
    s.pc.toNat % 2 = 0 ∧ WrapperFetchPermission s ∧
    instructionBits s.mem s.pc = (callSite l e).encoding.fetchResult := by
  obtain ⟨even,exec,bits⟩ := h.instructions _ (member l e)
  have eq : ({s with pc := base + BitVec.ofNat 64 (callSite l e).offset} : CPU) = s := by rw [← pc]
  exact ⟨pc ▸ even,eq ▸ exec,by rw [pc];exact bits⟩

inductive ResumeRun (l : LinkLayout) (base : Word) (n : Nat) (s : CPU) : CPU → Prop where
  | skip (other : s.pc ≠ base+300) : ResumeRun l base n s s
  | call {u p layout m out trace} (pc : s.pc = base+300)
      (even : s.pc.toNat % 2 = 0) (exec : WrapperFetchPermission s)
      (bits : instructionBits s.mem s.pc = (callSite l .ownedKey).encoding.fetchResult)
      (child : KeyRun l base s u n p layout m out trace)
      (linked : u = projection layout out (entryState l .ownedKey base s))
      (resume : Run l base u (keyPath (u.reg 10)) (keyResume u)) :
      ResumeRun l base n s (keyResume u)

theorem entry_permissions (l : LinkLayout) (base : Word) (s : CPU) {u : CPU}
    (keep : SamePermission (entryState l .ownedKey base s) u) : SamePermission s u := by
  intro a
  have h := keep a
  have mem : (entryState l .ownedKey base s).mem = s.mem := by simp [entryState,CPU.put]
  rw [mem] at h
  exact h

theorem connect_key {place layout m out tr u} (h : KeyRun l base s u n place layout m out tr)
    (linked : u = projection layout out (entryState l .ownedKey base s))
    (perms : SamePermission s u) (pc : s.pc = base+300)
    (sep : ∀ a, P a → layout.observed a ∧ ¬OwnedKey.RISCV64.OwnedPhysical place m (layout.backing a))
    (text : covers P base (bytes l).length) (code : Installed l base s) :
    ResumeRun l base n s (keyResume u) ∧ ScanFrame P s (keyResume u) ∧ Installed l base (keyResume u) := by
  have link := h.before.regs.gprs 1
  rw [show readGpr m 1 = (m.regs.get? .x1).map id from rfl,Option.map_id] at link
  have ret : (entryState l .ownedKey base s).reg 1 = base + 304 := by
    simp [entryState,CPU.reg,CPU.put,CPU.advance,pc,BitVec.add_assoc]
  rw [ret,h.entry.linkReg] at link
  have back : u.pc = base + 304 :=
    (Option.some.inj (h.after.regs.pc.symm.trans h.done.2)).trans (Option.some.inj link)
  have f := (key_path u base back).2.2
  obtain ⟨even,exec,bits⟩ := code.call .ownedKey pc
  have loaded := code.retained (t := u) perms (fun i hi => (h.saved sep).memory _ (text i hi))
  have resume : Run l base u (keyPath (u.reg 10)) (keyResume u) :=
    ⟨loaded,resume_fragment l u base back,rfl⟩
  have same : SamePermission u (keyResume u) := by
    intro a
    change _ = (execute (keyPath (u.reg 10)) u).mem.perm a
    rw [f.memory]
  exact ⟨.call pc even exec bits h linked resume,h.resumed sep pc,
    loaded.retained (t := keyResume u) same (fun i hi => (f.scan_frame P).memory _ (text i hi))⟩

theorem KeyGrant.fetch (g : KeyGrant P l base s n) (pc : s.pc = base+300)
    (text : covers P base (bytes l).length) (code : Installed l base s) :
    ∃ t, Resumed l base n s t ∧ ResumeRun l base n s t ∧ ScanFrame P s t ∧ Installed l base t := by
  obtain ⟨place,layout,m,v,e,sep,region,bytes⟩ := g
  obtain ⟨out,tr,done,_⟩ := owned_terminates _ _ _ e
  have proj := key_projection v e done
  let u := projection layout out (entryState l .ownedKey base s)
  have h : KeyRun l base s u n place layout m out tr := ⟨v,proj.mapped,e,done,region,bytes⟩
  have perms := entry_permissions l base s (u := u) proj.same
  exact ⟨keyResume u,.call pc h,connect_key h rfl perms pc sep text code⟩

end Discv5.Step.RISCV64
