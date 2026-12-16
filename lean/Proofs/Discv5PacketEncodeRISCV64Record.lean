import Proofs.Discv5PacketEncodeRISCV64Steps

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view advanceData)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {linked : LinkedImage} {base stop : Address} {s : Machine}

def record0 (s : Machine) (base off : Address) :=
  advanceData s (base+270#64) .x11 off
def record1 (s : Machine) (base head off : Address) :=
  advanceData (record0 s base off) (base+272#64) .x11 (off+head)
def record2 (s : Machine) (base head off : Address) :=
  advanceData (record1 s base head off) (base+276#64) .x11 (head+off+200#64)
def recordArgs (s : Machine) (base head off count : Address) :=
  advanceData (record2 s base head off) (base+278#64) .x12 count

def recordTrace (linked : LinkedImage) (s : Machine) (base head off : Address) : List (Machine × Site) :=
  [(s,siteAt linked 87), (record0 s base off,siteAt linked 88),
   (record1 s base head off,siteAt linked 89), (record2 s base head off,siteAt linked 90)]

/-- Only the program counters and a1 are changed before the last load. -/
inductive Setup (s : Machine) : Machine → Prop where
  | initial : Setup s s
  | next {t : Machine} (h : Setup s t) (pc : Address) : Setup s (put t .nextPC pc)
  | value {t : Machine} (h : Setup s t) (pc v : Address) : Setup s (advanceData t pc .x11 v)

theorem Setup.header {t : Machine} (h : Setup s t) :
    t.regs.get? .x9 = s.regs.get? .x9 := by
  induction h with
  | initial => rfl
  | next _ _ ih => exact (read_put_other _ _ _ _ (by decide)).trans ih
  | value _ _ _ ih =>
    unfold advanceData
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide),ih]

theorem record_path {p : Placement} {head off count : Address}
    (region : ∀ t, Setup s t → Ready linked p t base stop)
    (readOffset : ∀ t, Setup s t → WordRead p t (head+208#64))
    (readCount : ∀ t, Setup s t → WordRead p t (head+216#64))
    (pc : s.regs.get? .PC = some (sitePC linked base 87))
    (header : s.regs.get? .x9 = some head)
    (offset : mappedBytes (view p s) (head+208#64) 8 = off)
    (length : mappedBytes (view p s) (head+216#64) 8 = count) :
    BodyReplay linked base stop s (recordTrace linked s base head off)
      (recordArgs s base head off count) ∧
    (recordArgs s base head off count).regs.get? .PC = some (sitePC linked base 91) := by
  let a := record0 s base off
  let b := record1 s base head off
  let c := record2 s base head off
  have ka : Setup s a := .value .initial _ _
  have kb : Setup s b := .value ka _ _
  have kc : Setup s c := .value kb _ _
  have e87 : fallPC linked base 87 = base+270#64 := by rw [fallPC,sitePC,BitVec.add_assoc]; rfl
  have e88 : fallPC linked base 88 = base+272#64 := by rw [fallPC,sitePC,BitVec.add_assoc]; rfl
  have e89 : fallPC linked base 89 = base+276#64 := by rw [fallPC,sitePC,BitVec.add_assoc]; rfl
  have e90 : fallPC linked base 90 = base+278#64 := by rw [fallPC,sitePC,BitVec.add_assoc]; rfl
  have first : BodyReplay linked base stop s [(s,siteAt linked 87)] a := by
    have run := load_dword (region s .initial) 87 pc (.Regidx 9) (.Regidx 11) 208 head
      rfl header (readOffset _ (.next .initial _))
    have value : mappedBytes (view p s) (head+(208 : BitVec 12).signExtend 64) 8 = off := offset
    dsimp only at run
    rw [value,registerStep,e87] at run
    exact run
  have second : BodyReplay linked base stop a [(a,siteAt linked 88)] b := by
    have arg : a.regs.get? .x11 = some off :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := add_registers (region a ka) 88 (read_put _ _ _) (.Regidx 9) (.Regidx 11)
      (.Regidx 11) off head rfl arg (ka.header.trans header)
    rw [registerStep,e88] at run
    exact run
  have third : BodyReplay linked base stop b [(b,siteAt linked 89)] c := by
    have arg : b.regs.get? .x11 = some (off+head) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := add_register_immediate (region b kb) 89 (read_put _ _ _)
      (.Regidx 11) (.Regidx 11) 200 (off+head) rfl arg
    rw [registerStep,e89,BitVec.add_comm off head] at run
    exact run
  have last : BodyReplay linked base stop c [(c,siteAt linked 90)] (recordArgs s base head off count) := by
    have run := load_dword (region c kc) 90 (read_put _ _ _) (.Regidx 9) (.Regidx 12)
      216 head rfl (kc.header.trans header) (readCount _ (.next kc _))
    have value : mappedBytes (view p c) (head+(216 : BitVec 12).signExtend 64) 8 = count := length
    dsimp only at run
    rw [value,registerStep,e90] at run
    exact run
  exact ⟨first.append (second.append (third.append last)),read_put _ _ _⟩

theorem record_abi (s : Machine) (base head off count : Address) :
    let t := recordArgs s base head off count
    t.regs.get? .x10 = s.regs.get? .x10 ∧ t.regs.get? .x11 = some (head+off+200#64) ∧
    t.regs.get? .x12 = some count ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧ t.mem = s.mem := by
  simp [recordArgs,record2,record1,record0,advanceData,read_put_other,read_put]
  rfl

end Discv5.PacketEncode.RISCV64
