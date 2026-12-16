import Proofs.Discv5PacketEncodeRISCV64Branch

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000

variable {linked : LinkedImage} {p : Placement} {base stop : Address} {s t : Machine}

/-- Register changes during preflight leave the data and executable mappings intact. -/
inductive Routing (s : Machine) : Machine → Prop where
  | entry : Routing s s
  | next {t : Machine} (h : Routing s t) (pc : Address) : Routing s (put t .nextPC pc)
  | branch {t : Machine} (h : Routing s t) (pc : Address) : Routing s (branchState t pc)
  | data {t : Machine} (h : Routing s t) (pc : Address) (r : Register) (val : RegisterType r)
      (ok : r = .x5 ∨ r = .x17 ∨ r = .x23 ∨ r = .x24 ∨ r = .x10) :
      Routing s (advanceData t pc r val)

theorem Routing.keeps (h : Routing s t) (r : Register) (fixed : r ≠ .PC ∧ r ≠ .nextPC ∧
    r ≠ .x5 ∧ r ≠ .x17 ∧ r ≠ .x23 ∧ r ≠ .x24 ∧ r ≠ .x10) :
    t.regs.get? r = s.regs.get? r := by
  induction h with
  | entry => rfl
  | next _ _ ih => exact (read_put_other _ _ _ _ (by grind)).trans ih
  | branch _ _ ih =>
    unfold branchState
    rw [read_put_other _ _ _ _ (by grind),read_put_other _ _ _ _ (by grind),ih]
  | data _ _ _ _ _ ih =>
    unfold advanceData
    rw [read_put_other _ _ _ _ (by grind),read_put_other _ _ _ _ (by grind),
      read_put_other _ _ _ _ (by grind),ih]

theorem Routing.memory (h : Routing s t) : t.mem = s.mem := by
  induction h with
  | entry => rfl
  | next _ _ ih => exact ih
  | branch _ _ ih => exact ih
  | data _ _ _ _ _ ih => exact ih

def RouteReady (linked : LinkedImage) (p : Placement) (s : Machine) (base stop : Address) :=
  ∀ t, Routing s t → Ready linked p t base stop

theorem branch_path (region : RouteReady linked p s base stop) (prior : Routing s t)
    (i yes no : SiteIndex) (pc : t.regs.get? .PC = some (sitePC linked base i))
    (lhs rhs : regidx) (imm : BitVec 13) (test : bop)
    (op : (siteAt linked i).scalar = .BTYPE (imm, rhs, lhs, test))
    (a b : Address) (left : decodeGPR t lhs = some a) (right : decodeGPR t rhs = some b)
    (taken : Bool) (check : branchTaken test a b = taken)
    (jump : BitVec.ofNat 64 (siteAt linked i).offset + imm.signExtend 64 =
      BitVec.ofNat 64 (siteAt linked yes).offset)
    (fall : BitVec.ofNat 64 (siteAt linked i).offset + BitVec.ofNat 64 (siteAt linked i).encoding.width =
      BitVec.ofNat 64 (siteAt linked no).offset) :
    BodyReplay linked base stop t [(t,siteAt linked i)]
      (branchState t (sitePC linked base (if taken then yes else no))) := by
  have target : sitePC linked base i + imm.signExtend 64 = sitePC linked base yes := by
    rw [sitePC,BitVec.add_assoc,jump]; rfl
  have following : fallPC linked base i = sitePC linked base no := by
    rw [fallPC,sitePC,BitVec.add_assoc,fall]; rfl
  have run := branch_register (region _ prior) i pc lhs rhs imm test op a b left right
    (region _ (.next prior _)).compressed (by rw [target]; exact site_aligned (region _ prior) yes)
  dsimp only at run
  rw [check,target,following] at run
  cases taken <;> exact run

def flagSite (flag : Address) : SiteIndex :=
  if flag = 0#64 then 33 else if flag = 1#64 then 33 else if flag ≠ 2#64 then 158 else 29

def afterOrdinary (s : Machine) (base : Address) := branchState s (base+56#64)
def challengeLength (s : Machine) (base : Address) :=
  advanceData (afterOrdinary s base) (base+58#64) .x5 24#64
def challengeTest (s : Machine) (base : Address) :=
  advanceData (challengeLength s base) (base+60#64) .x17 1#64
def afterChallenge (s : Machine) (base : Address) := branchState (challengeTest s base) (base+64#64)
def handshakeTest (s : Machine) (base : Address) :=
  advanceData (afterChallenge s base) (base+66#64) .x17 2#64

def flagState (linked : LinkedImage) (base : Address) (s : Machine) (flag : Address) :=
  if flag = 0#64 then branchState s (base+86#64)
  else if flag = 1#64 then branchState (challengeTest s base) (base+86#64)
  else branchState (handshakeTest s base) (sitePC linked base (if flag ≠ 2#64 then 158 else 29))

def flagTrace (linked : LinkedImage) (base : Address) (s : Machine) (flag : Address) :=
  let first := [(s,siteAt linked 23)]
  let second := [(afterOrdinary s base,siteAt linked 24),(challengeLength s base,siteAt linked 25),
    (challengeTest s base,siteAt linked 26)]
  let last := [(afterChallenge s base,siteAt linked 27),(handshakeTest s base,siteAt linked 28)]
  if flag = 0#64 then first else if flag = 1#64 then first ++ second else first ++ (second ++ last)

theorem flag_path (region : RouteReady linked p s base stop) {flag : Address}
    (pc : s.regs.get? .PC = some (sitePC linked base 23))
    (code : s.regs.get? .x22 = some flag) :
    let t := flagState linked base s flag
    BodyReplay linked base stop s (flagTrace linked base s flag) t ∧
    t.regs.get? .PC = some (sitePC linked base (flagSite flag)) ∧ Routing s t := by
  let a := afterOrdinary s base
  let b := challengeLength s base
  let c := challengeTest s base
  let d := afterChallenge s base
  let e := handshakeTest s base
  have first := branch_path region .entry 23 33 24 pc (.Regidx 22) (.Regidx 0) 34 .BEQ rfl
    flag 0 code rfl (decide (flag = 0#64)) (by apply Bool.eq_iff_iff.mpr; simp [branchTaken]) rfl rfl
  dsimp only [flagState,flagTrace,flagSite]
  by_cases ordinary : flag = 0#64
  · simp only [if_pos ordinary]
    rw [decide_eq_true ordinary] at first
    exact ⟨first,read_put _ _ _,.branch .entry _⟩
  simp only [if_neg ordinary]
  rw [decide_eq_false ordinary] at first
  have pa : Routing s a := .branch .entry _
  have pb : Routing s b := .data pa _ .x5 _ (by decide)
  have pc' : Routing s c := .data pb _ .x17 _ (by decide)
  have s24 : BodyReplay linked base stop a [(a,siteAt linked 24)] b := by
    have run := add_register_immediate (region _ pa) 24 (read_put _ _ _) (.Regidx 0) (.Regidx 5) 24 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have s25 : BodyReplay linked base stop b [(b,siteAt linked 25)] c := by
    have run := add_register_immediate (region _ pb) 25 (read_put _ _ _) (.Regidx 0) (.Regidx 17) 1 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have one : c.regs.get? .x17 = some 1#64 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have s26 := branch_path region pc' 26 33 27 (read_put _ _ _) (.Regidx 22) (.Regidx 17) 26 .BEQ rfl
    flag 1 ((pc'.keeps .x22 (by decide)).trans code) one (decide (flag = 1#64))
    (by apply Bool.eq_iff_iff.mpr; simp [branchTaken]) rfl rfl
  by_cases challenge : flag = 1#64
  · simp only [if_pos challenge]
    rw [decide_eq_true challenge] at s26
    exact ⟨first.append (s24.append (s25.append s26)),read_put _ _ _,.branch pc' _⟩
  simp only [if_neg challenge]
  rw [decide_eq_false challenge] at s26
  have pd : Routing s d := .branch pc' _
  have pe : Routing s e := .data pd _ .x17 _ (by decide)
  have s27 : BodyReplay linked base stop d [(d,siteAt linked 27)] e := by
    have run := add_register_immediate (region _ pd) 27 (read_put _ _ _) (.Regidx 0) (.Regidx 17) 2 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have two : e.regs.get? .x17 = some 2#64 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have s28 := branch_path region pe 28 158 29 (read_put _ _ _) (.Regidx 22) (.Regidx 17) 430 .BNE rfl
    flag 2 ((pe.keeps .x22 (by decide)).trans code) two (decide (flag ≠ 2#64))
    (by apply Bool.eq_iff_iff.mpr; simp [branchTaken]) rfl rfl
  simp only [decide_eq_true_eq] at s28
  exact ⟨first.append ((s24.append (s25.append s26)).append (s27.append s28)),read_put _ _ _,.branch pe _⟩

theorem flag_result (linked : LinkedImage) (base : Address) (s : Machine) (flag : Address) :
    let t := flagState linked base s flag
    t.regs.get? .x5 = (if flag = 0#64 then s.regs.get? .x5 else some 24#64) ∧
    t.mem = s.mem := by
  dsimp only [flagState]
  split
  · simp [branchState,read_put_other]; rfl
  · split <;>
      simp [handshakeTest,afterChallenge,challengeTest,challengeLength,afterOrdinary,branchState,
        advanceData,read_put_other,read_put] <;> rfl

end Discv5.PacketEncode.RISCV64
