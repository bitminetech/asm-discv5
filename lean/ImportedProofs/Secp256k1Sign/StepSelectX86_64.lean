import ImportedProofs.Secp256k1Sign.StepTagCodeX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open Discv5.PacketEncode.X86_64 (is_different)

def Destinations (base : Val) :=
  ∀ t : Tag, canonical (base + BitVec.ofNat 64 (tagOffset t.next)) = true

theorem test_effect (s : Cpu) (base : Word) (t : Tag)
    (pc : s.rip = base + BitVec.ofNat 64 (tagOffset (some t)))
    (live : s.ms = none) (safe : Destinations base) :
    let u := execute (tagCode t) s
    u.rip = base + BitVec.ofNat 64
      (if s.regs.rcx = t.value then bodyOffset (some t) else tagOffset t.next) ∧
    u.regs = s.regs ∧ u.ms = none ∧ u.flags.df = s.flags.df ∧ u.mem = s.mem := by
  let f := Flags.sub .q s.regs.rcx t.value s.flags
  let u := {s with rip := s.rip + 4, flags := f}
  have cmp : step ⟨.bin .cmp .q (.reg .rcx) (.imm t.value),4⟩ s = u := by
    rw [step_cmp_reg_imm _ _ _ live]
    simp [u,f,Cpu.getReg,Regs.get]
  have jump : u.rip + BitVec.ofNat 64 2 + tagDelta t =
      base + BitVec.ofNat 64 (tagOffset t.next) := by
    change s.rip+4+2+tagDelta t = _
    rw [pc,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    cases t <;> rfl
  have cond : Cc.ne.eval u.flags = decide (s.regs.rcx ≠ t.value) := is_different _ _ _
  simp only [tagCode,execute,List.foldl_cons,List.foldl_nil,cmp]
  rw [step_jcc .ne _ (show u.ms = none from live) (fun _ => jump.symm ▸ safe t),cond]
  by_cases h : s.regs.rcx = t.value
  · rw [decide_eq_false (not_not.mpr h),if_pos h]
    refine ⟨?_,rfl,live,rfl,rfl⟩
    change s.rip + 4 + 2 = _
    rw [pc,BitVec.add_assoc,BitVec.add_assoc]
    cases t <;> rfl
  · rw [decide_eq_true h,if_neg h]
    exact ⟨jump,rfl,live,rfl,rfl⟩

def selector (kind : Word) (ts : List Tag) :=
  (testedTags kind ts).flatMap tagCode

theorem select_effect (s : Cpu) (base : Word) (live : s.ms = none) (safe : Destinations base)
    {first : Option Tag} {ts : List Tag}
    (ordered : Ordered first ts) (pc : s.rip = base + BitVec.ofNat 64 (tagOffset first)) :
    let u := execute (selector (s.regs.rcx) ts) s
    u.rip = base + BitVec.ofNat 64 (bodyOffset (picked (s.regs.rcx) ts)) ∧
    u.regs = s.regs ∧ u.ms = none ∧ u.flags.df = s.flags.df ∧ u.mem = s.mem := by
  induction ordered generalizing s with
  | nil => exact ⟨pc,rfl,live,rfl,rfl⟩
  | @cons t ts _ ih =>
    obtain ⟨ip,regs,on,df,mem⟩ := test_effect s base t pc live safe
    unfold selector
    rw [testedTags,picked]
    by_cases same : s.regs.rcx = t.value
    · rw [if_pos same,if_pos same,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rw [if_pos same] at ip
      exact ⟨ip,regs,on,df,mem⟩
    rw [if_neg same,if_neg same,List.flatMap_cons,execute_append]
    rw [if_neg same] at ip
    obtain ⟨last,r,h,v,m⟩ := ih _ on ip
    have tag := congrArg Regs.rcx regs
    rw [tag] at last r h v m
    exact ⟨last,r.trans regs,h,v.trans df,m.trans mem⟩

end Discv5.Step.X86_64
