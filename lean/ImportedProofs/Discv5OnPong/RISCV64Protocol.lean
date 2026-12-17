import ImportedProofs.Discv5OnPong.RISCV64Store
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

variable {c : Driver p base l i d code initial}

theorem choose_family (guard : Guard p base initial s) (h : Pinned p base l code initial (sitePC base 65) s)
    (size : s.regs.get? .x22 = some (BitVec.ofNat 64 (octets i)))
    (len : (seen i).bytes.length = octets i)
    (width : (seen i).bytes.length = 4 ∨ (seen i).bytes.length = 16) :
    ∃ u, BodyReplay base (link initial) s (versionsTrace base ++ familyTrace base ++
        (if octets i = 4 then [] else sixTrace base)) u ∧
      Kept s u ∧ Travel s u ∧ u.regs.get? .PC = some (sitePC base 69) ∧
      u.regs.get? .x5 = some (seen i).family ∧
      ∀ r : Register, r ≠ .x5 → r ≠ .x17 → r ≠ .PC → r ≠ .nextPC →
        u.regs.get? r = s.regs.get? r := by
  obtain ⟨one,k1⟩ := versions_run guard h.pc
  have m1 := travel_versions base s
  have g := Guard.follow guard k1 m1.mem
  have pc := m1.pins h (advance_pc _ _ _ _)
  have arg : (versionsState base s).regs.get? .x22 = some (BitVec.ofNat 64 (octets i)) := by
    rw [versionsState,advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact size
  obtain ⟨two,k2⟩ := family_run g pc.pc arg
  have m := m1.trans (travel_family base (BitVec.ofNat 64 (octets i)) (versionsState base s))
  have k := k1.trans k2
  have cur := m.pins h (branch_pc _ _)
  have kept (r : Register) (a : r ≠ .x5) (b : r ≠ .x17) (c : r ≠ .PC) (d : r ≠ .nextPC) :
      (familyState base (BitVec.ofNat 64 (octets i)) (versionsState base s)).regs.get? r = s.regs.get? r := by
    simp (disch := assumption) only [familyState,branchState,versionsState,advanceData,read_put_other]
  rw [len] at width
  rcases width with four | six
  · rw [if_pos four,List.append_nil]
    have pick : familyTarget (BitVec.ofNat 64 (octets i)) = 69 := by rw [four]; rfl
    rw [pick] at cur
    refine ⟨_,one.append two,k,m,cur.pc,?_,kept⟩
    simp (disch := decide) only [Observation.family,len,if_pos four,familyState,branchState,
      advanceData,versionsState,read_put_other,read_put]
  · have neq : octets i ≠ 4 := by omega
    rw [if_neg neq]
    have pick : familyTarget (BitVec.ofNat 64 (octets i)) = 68 := by rw [six]; rfl
    rw [pick] at cur
    obtain ⟨three,k3⟩ := six_run (Guard.follow guard k m.mem) cur.pc
    refine ⟨_,(one.append two).append three,k.trans k3,m.trans (travel_six _ _),advance_pc _ _ _ _,?_,?_⟩
    · rw [Observation.family,len,if_neg neq]
      unfold sixState
      exact advance_here _ _ _ _ (by decide)
    · intro r a b c d
      rw [sixState,advance_other _ _ _ _ _ c a d]
      exact kept r a b c d

theorem version_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .version s) (guard : Guard p base initial s)
    (mapping : Contiguous p (baseAt l d 24))
    (write : ∀ t, Kept s t → t.mem = s.mem → Discv5.Bucket.RISCV64.OrdinaryWordWrite
      (put t .nextPC (fallPC base 69)) (baseAt l d 24) (p.physical (baseAt l d 24))) :
    Total (Step c) (Audit c) (.body .version) s (Inv p base l i d code initial .payload) := by
  obtain ⟨h,selected,seq,req,loc,len,ptr,size,slotReg,m,res,first⟩ := w
  have area : SendMessage.Within (Crypto.Baseline.Region.mk (baseAt l d 24) 8) l.actions :=
    piece_in o.before.valid res.changed.room (by decide : 24+8 ≤ 80) (by decide)
  have align := action_aligned o.before.valid res.changed.room (by decide : 24+8 ≤ 80) (by decide)
  obtain ⟨u,path,kept,step,atWrite,word,regs⟩ := choose_family guard h size len loc.size
  have endReg := regs .x20 (by decide) (by decide) (by decide) (by decide)
  have store := versionWrite_run (Guard.follow guard kept step.mem) atWrite (endReg.trans slotReg)
    word (write u kept step.mem) align
  obtain ⟨patch,pins⟩ := edit o (seen i).family 69 area mapping (step.pins h atWrite)
  rw [show fallPC base 69 = sitePC base 70 from pc_add base 69 70 _ rfl] at pins
  rw [step.data p] at patch
  obtain ⟨addressed,empty⟩ := res.set o.before.valid o.envelope first patch
  apply local_step (path.append store) (by intro e; cases e)
  exact ⟨pins,selected,
    by rw [versionWriteState,stored_other _ _ _ _ _ _ _ (by decide) (by decide),
      regs _ (by decide) (by decide) (by decide) (by decide)]; exact seq,
    by rw [versionWriteState,stored_other _ _ _ _ _ _ _ (by decide) (by decide),
      regs _ (by decide) (by decide) (by decide) (by decide)]; exact req,
    loc,
    len,
    by rw [versionWriteState,stored_other _ _ _ _ _ _ _ (by decide) (by decide),
      regs _ (by decide) (by decide) (by decide) (by decide)]; exact ptr,
    by rw [versionWriteState,stored_other _ _ _ _ _ _ _ (by decide) (by decide),
      regs _ (by decide) (by decide) (by decide) (by decide)]; exact size,
    by rw [versionWriteState,stored_other _ _ _ _ _ _ _ (by decide) (by decide),
      regs _ (by decide) (by decide) (by decide) (by decide)]; exact slotReg,
    addressed,empty⟩

end Discv5.OnPong.RISCV64
