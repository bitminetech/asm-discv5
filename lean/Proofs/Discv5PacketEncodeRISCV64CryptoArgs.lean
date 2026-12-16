import Proofs.Discv5PacketEncodeRISCV64SeqArgs

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData)

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {linked : LinkedImage} {base stop : Address} {s : Machine} {p : Placement}

inductive Preparing (s : Machine) : Machine → Prop where
  | start : Preparing s s
  | arg10 {t : Machine} (prior : Preparing s t) (pc value : Address) :
      Preparing s (advanceData t pc .x10 value)
  | arg11 {t : Machine} (prior : Preparing s t) (pc value : Address) :
      Preparing s (advanceData t pc .x11 value)
  | arg12 {t : Machine} (prior : Preparing s t) (pc value : Address) :
      Preparing s (advanceData t pc .x12 value)
  | arg13 {t : Machine} (prior : Preparing s t) (pc value : Address) :
      Preparing s (advanceData t pc .x13 value)
  | arg14 {t : Machine} (prior : Preparing s t) (pc value : Address) :
      Preparing s (advanceData t pc .x14 value)

theorem Preparing.keeps {t : Machine} (h : Preparing s t) (r : Register)
    (fixed : r ≠ .PC ∧ r ≠ .nextPC ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14) :
    t.regs.get? r = s.regs.get? r := by
  induction h with
  | start => rfl
  | arg10 _ _ _ ih | arg11 _ _ _ ih | arg12 _ _ _ ih | arg13 _ _ _ ih | arg14 _ _ _ ih =>
    unfold advanceData
    rw [read_put_other _ _ _ _ (by grind),read_put_other _ _ _ _ (by grind),
      read_put_other _ _ _ _ (by grind),ih]

def ctr1 (s : Machine) (base dest : Address) :=
  advanceData (s) (base+382#64) .x10 (dest)
def ctr2 (s : Machine) (base dest head : Address) :=
  advanceData (ctr1 s base dest) (base+384#64) .x11 (head)
def ctr3 (s : Machine) (base dest head sp : Address) :=
  advanceData (ctr2 s base dest head) (base+386#64) .x12 (sp + 112#64)
def ctrArgs (s : Machine) (base dest head sp : Address) :=
  advanceData (ctr3 s base dest head sp) (base+388#64) .x13 (sp + 632#64)

def ctrTrace (linked : LinkedImage) (s : Machine) (base dest head sp : Address) : List (Machine × Site) :=
  [(s, siteAt linked 121),
   (ctr1 s base dest, siteAt linked 122),
   (ctr2 s base dest head, siteAt linked 123),
   (ctr3 s base dest head sp, siteAt linked 124)]

theorem ctr_path {dest head sp : Address}
    (region : ∀ t, Preparing s t → Ready linked p t base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 121))
    (get_dest : s.regs.get? .x18 = some dest)
    (get_head : s.regs.get? .x9 = some head)
    (get_sp : s.regs.get? .x2 = some sp) :
    let t := ctrArgs s base dest head sp
    BodyReplay linked base stop s (ctrTrace linked s base dest head sp) t ∧
    t.regs.get? .PC = some (sitePC linked base 125) ∧
    t.regs.get? .x10 = some (dest) ∧
    t.regs.get? .x11 = some (head) ∧
    t.regs.get? .x12 = some (sp + 112#64) ∧
    t.regs.get? .x13 = some (sp + 632#64) ∧
    t.mem = s.mem ∧ Preparing s t := by
  let u1 := ctr1 s base dest
  have f1 : Preparing s u1 := .arg10 .start _ _
  have e0 : BodyReplay linked base stop s [(s,siteAt linked 121)] u1 := by
    have run := move_register (region _ .start) 121 pc
      (.Regidx 18) (.Regidx 10) dest rfl
      get_dest
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u2 := ctr2 s base dest head
  have f2 : Preparing s u2 := .arg11 f1 _ _
  have e1 : BodyReplay linked base stop u1 [(u1,siteAt linked 122)] u2 := by
    have run := move_register (region _ f1) 122 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) head rfl
      ((f1.keeps .x9 (by decide)).trans get_head)
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u3 := ctr3 s base dest head sp
  have f3 : Preparing s u3 := .arg12 f2 _ _
  have e2 : BodyReplay linked base stop u2 [(u2,siteAt linked 123)] u3 := by
    have run := add_register_immediate (region _ f2) 123 (read_put _ _ _)
      (.Regidx 2) (.Regidx 12) 112 sp rfl
      ((f2.keeps .x2 (by decide)).trans get_sp)
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u4 := ctrArgs s base dest head sp
  have f4 : Preparing s u4 := .arg13 f3 _ _
  have e3 : BodyReplay linked base stop u3 [(u3,siteAt linked 124)] u4 := by
    have run := add_register_immediate (region _ f3) 124 (read_put _ _ _)
      (.Regidx 2) (.Regidx 13) 632 sp rfl
      ((f3.keeps .x2 (by decide)).trans get_sp)
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  refine ⟨e0.append (e1.append (e2.append (e3))),by cases linked <;> exact read_put _ _ _,?_,?_,?_,?_,rfl,f4⟩
  all_goals
    simp [ctr1,ctr2,ctr3,ctrArgs,
      advanceData,read_put_other,read_put] <;> rfl

def gcm1 (s : Machine) (base key : Address) :=
  advanceData (s) (base+456#64) .x10 (key)
def gcm2 (s : Machine) (base key head : Address) :=
  advanceData (gcm1 s base key) (base+460#64) .x11 (head + 16#64)
def gcm3 (s : Machine) (base key head msg : Address) :=
  advanceData (gcm2 s base key head) (base+462#64) .x12 (msg)
def gcm4 (s : Machine) (base key head msg : Address) :=
  advanceData (gcm3 s base key head msg) (base+466#64) .x13 (head + 528#64)
def gcmArgs (s : Machine) (base key head msg sp : Address) :=
  advanceData (gcm4 s base key head msg) (base+470#64) .x14 (sp + 1152#64)

def gcmTrace (linked : LinkedImage) (s : Machine) (base key head msg : Address) : List (Machine × Site) :=
  [(s, siteAt linked 145),
   (gcm1 s base key, siteAt linked 146),
   (gcm2 s base key head, siteAt linked 147),
   (gcm3 s base key head msg, siteAt linked 148),
   (gcm4 s base key head msg, siteAt linked 149)]

theorem gcm_path {key head msg sp : Address}
    (region : ∀ t, Preparing s t → Ready linked p t base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 145))
    (get_key : s.regs.get? .x19 = some key)
    (get_head : s.regs.get? .x9 = some head)
    (get_msg : s.regs.get? .x20 = some msg)
    (get_sp : s.regs.get? .x2 = some sp) :
    let t := gcmArgs s base key head msg sp
    BodyReplay linked base stop s (gcmTrace linked s base key head msg) t ∧
    t.regs.get? .PC = some (sitePC linked base 150) ∧
    t.regs.get? .x10 = some (key) ∧
    t.regs.get? .x11 = some (head + 16#64) ∧
    t.regs.get? .x12 = some (msg) ∧
    t.regs.get? .x13 = some (head + 528#64) ∧
    t.regs.get? .x14 = some (sp + 1152#64) ∧
    t.mem = s.mem ∧ Preparing s t := by
  let u1 := gcm1 s base key
  have f1 : Preparing s u1 := .arg10 .start _ _
  have e0 : BodyReplay linked base stop s [(s,siteAt linked 145)] u1 := by
    have run := move_register (region _ .start) 145 pc
      (.Regidx 19) (.Regidx 10) key rfl
      get_key
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u2 := gcm2 s base key head
  have f2 : Preparing s u2 := .arg11 f1 _ _
  have e1 : BodyReplay linked base stop u1 [(u1,siteAt linked 146)] u2 := by
    have run := add_register_immediate (region _ f1) 146 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) 16 head rfl
      ((f1.keeps .x9 (by decide)).trans get_head)
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u3 := gcm3 s base key head msg
  have f3 : Preparing s u3 := .arg12 f2 _ _
  have e2 : BodyReplay linked base stop u2 [(u2,siteAt linked 147)] u3 := by
    have run := move_register (region _ f2) 147 (read_put _ _ _)
      (.Regidx 20) (.Regidx 12) msg rfl
      ((f2.keeps .x20 (by decide)).trans get_msg)
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u4 := gcm4 s base key head msg
  have f4 : Preparing s u4 := .arg13 f3 _ _
  have e3 : BodyReplay linked base stop u3 [(u3,siteAt linked 148)] u4 := by
    have run := add_register_immediate (region _ f3) 148 (read_put _ _ _)
      (.Regidx 9) (.Regidx 13) 528 head rfl
      ((f3.keeps .x9 (by decide)).trans get_head)
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u5 := gcmArgs s base key head msg sp
  have f5 : Preparing s u5 := .arg14 f4 _ _
  have e4 : BodyReplay linked base stop u4 [(u4,siteAt linked 149)] u5 := by
    have run := add_register_immediate (region _ f4) 149 (read_put _ _ _)
      (.Regidx 2) (.Regidx 14) 1152 sp rfl
      ((f4.keeps .x2 (by decide)).trans get_sp)
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  refine ⟨e0.append (e1.append (e2.append (e3.append (e4)))),by cases linked <;> exact read_put _ _ _,?_,?_,?_,?_,?_,rfl,f5⟩
  all_goals
    simp [gcm1,gcm2,gcm3,gcm4,gcmArgs,
      advanceData,read_put_other,read_put] <;> rfl

def toMask1 (s : Machine) (base sp : Address) :=
  advanceData (s) (base+370#64) .x10 (sp + 136#64)
def toMask2 (s : Machine) (base sp head : Address) :=
  advanceData (toMask1 s base sp) (base+374#64) .x11 (head + 568#64)
def toMaskArgs (s : Machine) (base sp head length : Address) :=
  advanceData (toMask2 s base sp head) (base+376#64) .x12 (length)

def toMaskTrace (linked : LinkedImage) (s : Machine) (base sp head : Address) : List (Machine × Site) :=
  [(s, siteAt linked 117),
   (toMask1 s base sp, siteAt linked 118),
   (toMask2 s base sp head, siteAt linked 119)]

theorem toMask_path {sp head length : Address}
    (region : ∀ t, Preparing s t → Ready linked p t base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 117))
    (get_sp : s.regs.get? .x2 = some sp)
    (get_head : s.regs.get? .x9 = some head)
    (get_length : s.regs.get? .x5 = some length) :
    let t := toMaskArgs s base sp head length
    BodyReplay linked base stop s (toMaskTrace linked s base sp head) t ∧
    t.regs.get? .PC = some (sitePC linked base 120) ∧
    t.regs.get? .x10 = some (sp + 136#64) ∧
    t.regs.get? .x11 = some (head + 568#64) ∧
    t.regs.get? .x12 = some (length) ∧
    t.mem = s.mem ∧ Preparing s t := by
  let u1 := toMask1 s base sp
  have f1 : Preparing s u1 := .arg10 .start _ _
  have e0 : BodyReplay linked base stop s [(s,siteAt linked 117)] u1 := by
    have run := add_register_immediate (region _ .start) 117 pc
      (.Regidx 2) (.Regidx 10) 136 sp rfl
      get_sp
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u2 := toMask2 s base sp head
  have f2 : Preparing s u2 := .arg11 f1 _ _
  have e1 : BodyReplay linked base stop u1 [(u1,siteAt linked 118)] u2 := by
    have run := add_register_immediate (region _ f1) 118 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) 568 head rfl
      ((f1.keeps .x9 (by decide)).trans get_head)
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u3 := toMaskArgs s base sp head length
  have f3 : Preparing s u3 := .arg12 f2 _ _
  have e2 : BodyReplay linked base stop u2 [(u2,siteAt linked 119)] u3 := by
    have run := move_register (region _ f2) 119 (read_put _ _ _)
      (.Regidx 5) (.Regidx 12) length rfl
      ((f2.keeps .x5 (by decide)).trans get_length)
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  refine ⟨e0.append (e1.append (e2)),read_put _ _ _,?_,?_,?_,rfl,f3⟩
  all_goals
    simp [toMask1,toMask2,toMaskArgs,
      advanceData,read_put_other,read_put] <;> rfl

def fromMask1 (s : Machine) (base sp : Address) :=
  advanceData (s) (base+416#64) .x11 (sp + 656#64)
def fromMaskArgs (s : Machine) (base sp header : Address) :=
  advanceData (fromMask1 s base sp) (base+420#64) .x12 (header - 16#64)

def fromMaskTrace (linked : LinkedImage) (s : Machine) (base sp : Address) : List (Machine × Site) :=
  [(s, siteAt linked 133),
   (fromMask1 s base sp, siteAt linked 134)]

theorem fromMask_path {sp header : Address}
    (region : ∀ t, Preparing s t → Ready linked p t base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 133))
    (get_sp : s.regs.get? .x2 = some sp)
    (get_header : s.regs.get? .x23 = some header) :
    let t := fromMaskArgs s base sp header
    BodyReplay linked base stop s (fromMaskTrace linked s base sp) t ∧
    t.regs.get? .PC = some (sitePC linked base 135) ∧
    t.regs.get? .x11 = some (sp + 656#64) ∧
    t.regs.get? .x12 = some (header - 16#64) ∧
    t.mem = s.mem ∧ Preparing s t := by
  let u1 := fromMask1 s base sp
  have f1 : Preparing s u1 := .arg11 .start _ _
  have e0 : BodyReplay linked base stop s [(s,siteAt linked 133)] u1 := by
    have run := add_register_immediate (region _ .start) 133 pc
      (.Regidx 2) (.Regidx 11) 656 sp rfl
      get_sp
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u2 := fromMaskArgs s base sp header
  have f2 : Preparing s u2 := .arg12 f1 _ _
  have e1 : BodyReplay linked base stop u1 [(u1,siteAt linked 134)] u2 := by
    have run := add_register_immediate (region _ f1) 134 (read_put _ _ _)
      (.Regidx 23) (.Regidx 12) (-16) header rfl
      ((f1.keeps .x23 (by decide)).trans get_header)
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc,
      show header + (-16 : BitVec 12).signExtend 64 = header - 16#64 by rw [BitVec.sub_eq_add_neg]; rfl] at run
    exact run
  refine ⟨e0.append (e1),read_put _ _ _,?_,?_,rfl,f2⟩
  all_goals
    simp [fromMask1,fromMaskArgs,
      advanceData,read_put_other,read_put] <;> rfl

end Discv5.PacketEncode.RISCV64
