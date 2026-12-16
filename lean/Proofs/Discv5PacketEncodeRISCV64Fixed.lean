import Proofs.Discv5PacketEncodeRISCV64Entry

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData)

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {linked : LinkedImage} {base stop : Address} {s : Machine} {p : Placement}

inductive Filling (s : Machine) : Machine → Prop where
  | start : Filling s s
  | dst {t : Machine} (before : Filling s t) (pc v : Address) :
      Filling s (advanceData t pc .x10 v)
  | src {t : Machine} (before : Filling s t) (pc v : Address) :
      Filling s (advanceData t pc .x11 v)
  | count {t : Machine} (before : Filling s t) (pc v : Address) :
      Filling s (advanceData t pc .x12 v)

theorem Filling.same {t : Machine} (h : Filling s t) : t.mem = s.mem := by
  induction h <;> first | rfl | assumption

def clearIV1 (s : Machine) (base head : Address) :=
  advanceData (s) (base+136#64) .x10 (head + 552#64)
def clearIV2 (s : Machine) (base head : Address) :=
  advanceData (clearIV1 s base head) (base+138#64) .x11 (head)
def clearIVArgs (s : Machine) (base head : Address) :=
  advanceData (clearIV2 s base head) (base+140#64) .x12 (16#64)

def clearIVTrace (linked : LinkedImage) (s : Machine) (base head : Address) : List (Machine × Site) :=
  [(s, siteAt linked 48),
   (clearIV1 s base head, siteAt linked 49),
   (clearIV2 s base head, siteAt linked 50)]

theorem clearIV_path {head : Address}
    (region : ∀ t, Filling s t → Ready linked p t base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 48))
    (header : s.regs.get? .x9 = some head) :
    let t := clearIVArgs s base head
    BodyReplay linked base stop s (clearIVTrace linked s base head) t ∧
    t.regs.get? .PC = some (sitePC linked base 51) ∧
    t.regs.get? .x10 = some (head + 552#64) ∧
    t.regs.get? .x11 = some (head) ∧ t.regs.get? .x12 = some 16#64 ∧
    Filling s t := by
  let u1 := clearIV1 s base head
  have f1 : Filling s u1 := .dst .start _ _
  have e0 : BodyReplay linked base stop s [(s,siteAt linked 48)] u1 := by
    have run := add_register_immediate (region _ .start) 48 pc
      (.Regidx 9) (.Regidx 10) 552 head rfl header
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u2 := clearIV2 s base head
  have f2 : Filling s u2 := .src f1 _ _
  have input : u1.regs.get? .x9 = some head := by
    unfold u1 clearIV1 advanceData
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide),header]
  have e1 : BodyReplay linked base stop u1 [(u1,siteAt linked 49)] u2 := by
    have run := move_register (region _ f1) 49 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) head rfl input
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u3 := clearIVArgs s base head
  have f3 : Filling s u3 := .count f2 _ _
  have e2 : BodyReplay linked base stop u2 [(u2,siteAt linked 50)] u3 := by
    have run := add_register_immediate (region _ f2) 50 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 16 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  refine ⟨e0.append (e1.append e2),read_put _ _ _,?_,?_,?_,f3⟩
  all_goals
    simp [clearIVArgs,clearIV1,clearIV2,
      advanceData,read_put_other,read_put] <;> rfl

def nonce1 (s : Machine) (base dest _head : Address) :=
  advanceData (s) (base+174#64) .x10 (dest + 3#64)
def nonce2 (s : Machine) (base dest head : Address) :=
  advanceData (nonce1 s base dest head) (base+178#64) .x11 (head + 16#64)
def nonceArgs (s : Machine) (base dest head : Address) :=
  advanceData (nonce2 s base dest head) (base+180#64) .x12 (12#64)

def nonceTrace (linked : LinkedImage) (s : Machine) (base dest head : Address) : List (Machine × Site) :=
  [(s, siteAt linked 60),
   (nonce1 s base dest head, siteAt linked 61),
   (nonce2 s base dest head, siteAt linked 62)]

theorem nonce_path {dest head : Address}
    (region : ∀ t, Filling s t → Ready linked p t base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 60))
    (dst : s.regs.get? .x10 = some dest)
    (header : s.regs.get? .x9 = some head) :
    let t := nonceArgs s base dest head
    BodyReplay linked base stop s (nonceTrace linked s base dest head) t ∧
    t.regs.get? .PC = some (sitePC linked base 63) ∧
    t.regs.get? .x10 = some (dest + 3#64) ∧
    t.regs.get? .x11 = some (head + 16#64) ∧ t.regs.get? .x12 = some 12#64 ∧
    Filling s t := by
  let u1 := nonce1 s base dest head
  have f1 : Filling s u1 := .dst .start _ _
  have e0 : BodyReplay linked base stop s [(s,siteAt linked 60)] u1 := by
    have run := add_register_immediate (region _ .start) 60 pc
      (.Regidx 10) (.Regidx 10) 3 dest rfl dst
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u2 := nonce2 s base dest head
  have f2 : Filling s u2 := .src f1 _ _
  have input : u1.regs.get? .x9 = some head := by
    unfold u1 nonce1 advanceData
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide),header]
  have e1 : BodyReplay linked base stop u1 [(u1,siteAt linked 61)] u2 := by
    have run := add_register_immediate (region _ f1) 61 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) 16 head rfl input
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u3 := nonceArgs s base dest head
  have f3 : Filling s u3 := .count f2 _ _
  have e2 : BodyReplay linked base stop u2 [(u2,siteAt linked 62)] u3 := by
    have run := add_register_immediate (region _ f2) 62 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 12 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  refine ⟨e0.append (e1.append e2),read_put _ _ _,?_,?_,?_,f3⟩
  all_goals
    simp [nonceArgs,nonce1,nonce2,
      advanceData,read_put_other,read_put] <;> rfl

def sender1 (s : Machine) (base head : Address) :=
  advanceData (s) (base+212#64) .x11 (head + 40#64)
def senderArgs (s : Machine) (base head : Address) :=
  advanceData (sender1 s base head) (base+216#64) .x12 (32#64)

def senderTrace (linked : LinkedImage) (s : Machine) (base head : Address) : List (Machine × Site) :=
  [(s, siteAt linked 71),
   (sender1 s base head, siteAt linked 72)]

theorem sender_path {head : Address}
    (region : ∀ t, Filling s t → Ready linked p t base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 71))
    (header : s.regs.get? .x9 = some head) :
    let t := senderArgs s base head
    BodyReplay linked base stop s (senderTrace linked s base head) t ∧
    t.regs.get? .PC = some (sitePC linked base 73) ∧
    t.regs.get? .x10 = s.regs.get? .x10 ∧
    t.regs.get? .x11 = some (head + 40#64) ∧ t.regs.get? .x12 = some 32#64 ∧
    Filling s t := by
  let u1 := sender1 s base head
  have f1 : Filling s u1 := .src .start _ _
  have e0 : BodyReplay linked base stop s [(s,siteAt linked 71)] u1 := by
    have run := add_register_immediate (region _ .start) 71 pc
      (.Regidx 9) (.Regidx 11) 40 head rfl header
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u2 := senderArgs s base head
  have f2 : Filling s u2 := .count f1 _ _
  have e1 : BodyReplay linked base stop u1 [(u1,siteAt linked 72)] u2 := by
    have run := add_register_immediate (region _ f1) 72 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 32 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  refine ⟨e0.append e1,read_put _ _ _,?_,?_,?_,f2⟩
  all_goals
    simp [senderArgs,sender1,
      advanceData,read_put_other,read_put] <;> rfl

def signature1 (s : Machine) (base dest _head : Address) :=
  advanceData (s) (base+244#64) .x10 (dest + 2#64)
def signature2 (s : Machine) (base dest head : Address) :=
  advanceData (signature1 s base dest head) (base+248#64) .x11 (head + 96#64)
def signatureArgs (s : Machine) (base dest head : Address) :=
  advanceData (signature2 s base dest head) (base+252#64) .x12 (64#64)

def signatureTrace (linked : LinkedImage) (s : Machine) (base dest head : Address) : List (Machine × Site) :=
  [(s, siteAt linked 80),
   (signature1 s base dest head, siteAt linked 81),
   (signature2 s base dest head, siteAt linked 82)]

theorem signature_path {dest head : Address}
    (region : ∀ t, Filling s t → Ready linked p t base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 80))
    (dst : s.regs.get? .x10 = some dest)
    (header : s.regs.get? .x9 = some head) :
    let t := signatureArgs s base dest head
    BodyReplay linked base stop s (signatureTrace linked s base dest head) t ∧
    t.regs.get? .PC = some (sitePC linked base 83) ∧
    t.regs.get? .x10 = some (dest + 2#64) ∧
    t.regs.get? .x11 = some (head + 96#64) ∧ t.regs.get? .x12 = some 64#64 ∧
    Filling s t := by
  let u1 := signature1 s base dest head
  have f1 : Filling s u1 := .dst .start _ _
  have e0 : BodyReplay linked base stop s [(s,siteAt linked 80)] u1 := by
    have run := add_register_immediate (region _ .start) 80 pc
      (.Regidx 10) (.Regidx 10) 2 dest rfl dst
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u2 := signature2 s base dest head
  have f2 : Filling s u2 := .src f1 _ _
  have input : u1.regs.get? .x9 = some head := by
    unfold u1 signature1 advanceData
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide),header]
  have e1 : BodyReplay linked base stop u1 [(u1,siteAt linked 81)] u2 := by
    have run := add_register_immediate (region _ f1) 81 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) 96 head rfl input
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u3 := signatureArgs s base dest head
  have f3 : Filling s u3 := .count f2 _ _
  have e2 : BodyReplay linked base stop u2 [(u2,siteAt linked 82)] u3 := by
    have run := add_register_immediate (region _ f2) 82 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 64 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  refine ⟨e0.append (e1.append e2),read_put _ _ _,?_,?_,?_,f3⟩
  all_goals
    simp [signatureArgs,signature1,signature2,
      advanceData,read_put_other,read_put] <;> rfl

def ephemeral1 (s : Machine) (base head : Address) :=
  advanceData (s) (base+260#64) .x11 (head + 160#64)
def ephemeralArgs (s : Machine) (base head : Address) :=
  advanceData (ephemeral1 s base head) (base+264#64) .x12 (33#64)

def ephemeralTrace (linked : LinkedImage) (s : Machine) (base head : Address) : List (Machine × Site) :=
  [(s, siteAt linked 84),
   (ephemeral1 s base head, siteAt linked 85)]

theorem ephemeral_path {head : Address}
    (region : ∀ t, Filling s t → Ready linked p t base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 84))
    (header : s.regs.get? .x9 = some head) :
    let t := ephemeralArgs s base head
    BodyReplay linked base stop s (ephemeralTrace linked s base head) t ∧
    t.regs.get? .PC = some (sitePC linked base 86) ∧
    t.regs.get? .x10 = s.regs.get? .x10 ∧
    t.regs.get? .x11 = some (head + 160#64) ∧ t.regs.get? .x12 = some 33#64 ∧
    Filling s t := by
  let u1 := ephemeral1 s base head
  have f1 : Filling s u1 := .src .start _ _
  have e0 : BodyReplay linked base stop s [(s,siteAt linked 84)] u1 := by
    have run := add_register_immediate (region _ .start) 84 pc
      (.Regidx 9) (.Regidx 11) 160 head rfl header
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u2 := ephemeralArgs s base head
  have f2 : Filling s u2 := .count f1 _ _
  have e1 : BodyReplay linked base stop u1 [(u1,siteAt linked 85)] u2 := by
    have run := add_register_immediate (region _ f1) 85 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 33 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  refine ⟨e0.append e1,read_put _ _ _,?_,?_,?_,f2⟩
  all_goals
    simp [ephemeralArgs,ephemeral1,
      advanceData,read_put_other,read_put] <;> rfl

def idNonce1 (s : Machine) (base head : Address) :=
  advanceData (s) (base+288#64) .x11 (head + 72#64)
def idNonceArgs (s : Machine) (base head : Address) :=
  advanceData (idNonce1 s base head) (base+290#64) .x12 (16#64)

def idNonceTrace (linked : LinkedImage) (s : Machine) (base head : Address) : List (Machine × Site) :=
  [(s, siteAt linked 93),
   (idNonce1 s base head, siteAt linked 94)]

theorem idNonce_path {head : Address}
    (region : ∀ t, Filling s t → Ready linked p t base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 93))
    (header : s.regs.get? .x9 = some head) :
    let t := idNonceArgs s base head
    BodyReplay linked base stop s (idNonceTrace linked s base head) t ∧
    t.regs.get? .PC = some (sitePC linked base 95) ∧
    t.regs.get? .x10 = s.regs.get? .x10 ∧
    t.regs.get? .x11 = some (head + 72#64) ∧ t.regs.get? .x12 = some 16#64 ∧
    Filling s t := by
  let u1 := idNonce1 s base head
  have f1 : Filling s u1 := .src .start _ _
  have e0 : BodyReplay linked base stop s [(s,siteAt linked 93)] u1 := by
    have run := add_register_immediate (region _ .start) 93 pc
      (.Regidx 9) (.Regidx 11) 72 head rfl header
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u2 := idNonceArgs s base head
  have f2 : Filling s u2 := .count f1 _ _
  have e1 : BodyReplay linked base stop u1 [(u1,siteAt linked 94)] u2 := by
    have run := add_register_immediate (region _ f1) 94 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 16 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  refine ⟨e0.append e1,read_put _ _ _,?_,?_,?_,f2⟩
  all_goals
    simp [idNonceArgs,idNonce1,
      advanceData,read_put_other,read_put] <;> rfl

def wireIV1 (s : Machine) (base out _head : Address) :=
  advanceData (s) (base+406#64) .x10 (out + 24#64)
def wireIV2 (s : Machine) (base out head : Address) :=
  advanceData (wireIV1 s base out head) (base+408#64) .x11 (head)
def wireIVArgs (s : Machine) (base out head : Address) :=
  advanceData (wireIV2 s base out head) (base+410#64) .x12 (16#64)

def wireIVTrace (linked : LinkedImage) (s : Machine) (base out head : Address) : List (Machine × Site) :=
  [(s, siteAt linked 129),
   (wireIV1 s base out head, siteAt linked 130),
   (wireIV2 s base out head, siteAt linked 131)]

theorem wireIV_path {out head : Address}
    (region : ∀ t, Filling s t → Ready linked p t base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 129))
    (dst : s.regs.get? .x21 = some out)
    (header : s.regs.get? .x9 = some head) :
    let t := wireIVArgs s base out head
    BodyReplay linked base stop s (wireIVTrace linked s base out head) t ∧
    t.regs.get? .PC = some (sitePC linked base 132) ∧
    t.regs.get? .x10 = some (out + 24#64) ∧
    t.regs.get? .x11 = some (head) ∧ t.regs.get? .x12 = some 16#64 ∧
    Filling s t := by
  let u1 := wireIV1 s base out head
  have f1 : Filling s u1 := .dst .start _ _
  have e0 : BodyReplay linked base stop s [(s,siteAt linked 129)] u1 := by
    have run := add_register_immediate (region _ .start) 129 pc
      (.Regidx 21) (.Regidx 10) 24 out rfl dst
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u2 := wireIV2 s base out head
  have f2 : Filling s u2 := .src f1 _ _
  have input : u1.regs.get? .x9 = some head := by
    unfold u1 wireIV1 advanceData
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide),header]
  have e1 : BodyReplay linked base stop u1 [(u1,siteAt linked 130)] u2 := by
    have run := move_register (region _ f1) 130 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) head rfl input
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  let u3 := wireIVArgs s base out head
  have f3 : Filling s u3 := .count f2 _ _
  have e2 : BodyReplay linked base stop u2 [(u2,siteAt linked 131)] u3 := by
    have run := add_register_immediate (region _ f2) 131 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 16 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  refine ⟨e0.append (e1.append e2),read_put _ _ _,?_,?_,?_,f3⟩
  all_goals
    simp [wireIVArgs,wireIV1,wireIV2,
      advanceData,read_put_other,read_put] <;> rfl

end Discv5.PacketEncode.RISCV64
