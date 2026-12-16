import Proofs.Discv5PacketEncodeRISCV64Word

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData)

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {linked : LinkedImage} {base stop : Address} {s : Machine} {p : Placement}

open Discv5.Bucket.RISCV64 (view)

def bumpSize (s : Machine) (base dest : Address) :=
  advanceData s (base+202#64) .x10 (dest+2#64)

theorem bump_path {dest : Address} (start : Ready linked p s base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 68)) (dst : s.regs.get? .x10 = some dest) :
    let t := bumpSize s base dest
    BodyReplay linked base stop s [(s,siteAt linked 68)] t ∧
    t.regs.get? .PC = some (sitePC linked base 69) ∧
    t.regs.get? .x10 = some (dest + 2#64) ∧ t.mem = s.mem := by
  have run := add_register_immediate start 68 pc (.Regidx 10) (.Regidx 10) 2 dest rfl dst
  rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
  refine ⟨run,read_put _ _ _,?_,rfl⟩
  simp [bumpSize,advanceData,read_put_other,read_put]

def tailSource1 (s : Machine) (base dest : Address) :=
  advanceData s (base+476#64) .x10 dest
def tailSource2 (s : Machine) (base dest sp : Address) :=
  advanceData (tailSource1 s base dest) (base+480#64) .x11 (sp+1176#64)
def tailSourceArgs (s : Machine) (base dest sp : Address) :=
  advanceData (tailSource2 s base dest sp) (base+484#64) .x5 (sp+1152#64)
def sealedArgs (s : Machine) (base dest sp n : Address) :=
  advanceData (tailSourceArgs s base dest sp) (base+488#64) .x12 n

def sealedTrace (linked : LinkedImage) (s : Machine) (base dest sp : Address) : List (Machine × Site) :=
  [(s,siteAt linked 151),(tailSource1 s base dest,siteAt linked 152),
   (tailSource2 s base dest sp,siteAt linked 153),(tailSourceArgs s base dest sp,siteAt linked 154)]

theorem sealed_path {dest sp n : Address} (start : Ready linked p s base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 151))
    (dst : s.regs.get? .x25 = some dest) (ptr : s.regs.get? .x2 = some sp)
    (aReady : Ready linked p (tailSource1 s base dest) base stop)
    (bReady : Ready linked p (tailSource2 s base dest sp) base stop)
    (cReady : Ready linked p (tailSourceArgs s base dest sp) base stop)
    (grant : WordRead p (put (tailSourceArgs s base dest sp) .nextPC (fallPC linked base 154)) (sp+1168#64))
    (size : mappedBytes (view p s) (sp+1168#64) 8 = n) :
    let t := sealedArgs s base dest sp n
    BodyReplay linked base stop s (sealedTrace linked s base dest sp) t ∧
    t.regs.get? .PC = some (sitePC linked base 155) ∧ t.regs.get? .x10 = some dest ∧
    t.regs.get? .x11 = some (sp+1176#64) ∧ t.regs.get? .x12 = some n ∧ t.mem = s.mem := by
  let a := tailSource1 s base dest
  let b := tailSource2 s base dest sp
  let c := tailSourceArgs s base dest sp
  have e0 : BodyReplay linked base stop s [(s,siteAt linked 151)] a := by
    have run := move_register start 151 pc (.Regidx 25) (.Regidx 10) dest rfl dst
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have e1 : BodyReplay linked base stop a [(a,siteAt linked 152)] b := by
    have h : a.regs.get? .x2 = some sp := by simp [a,tailSource1,advanceData,read_put_other,ptr]
    have run := add_register_immediate aReady 152 (read_put _ _ _) (.Regidx 2) (.Regidx 11) 1176 sp rfl h
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have e2 : BodyReplay linked base stop b [(b,siteAt linked 153)] c := by
    have h : b.regs.get? .x2 = some sp := by simp [b,tailSource2,tailSource1,advanceData,read_put_other,ptr]
    have run := add_register_immediate bReady 153 (read_put _ _ _) (.Regidx 2) (.Regidx 5) 1152 sp rfl h
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have e3 : BodyReplay linked base stop c [(c,siteAt linked 154)] (sealedArgs s base dest sp n) := by
    have h : c.regs.get? .x5 = some (sp+1152#64) := by
      simp [c,tailSourceArgs,advanceData,read_put_other,read_put]
    have addr : sp+1152#64+(16 : BitVec 12).signExtend 64 = sp+1168#64 := by
      rw [BitVec.add_assoc]; rfl
    have run := load_dword cReady 154 (read_put _ _ _) (.Regidx 5) (.Regidx 12) 16 (sp+1152#64)
      rfl h (by rw [addr]; exact grant)
    have value : mappedBytes (view p (tailSourceArgs s base dest sp)) (sp+1168#64) 8 = n := size
    dsimp only at run
    rw [addr,value,registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  refine ⟨e0.append (e1.append (e2.append e3)),read_put _ _ _,?_,?_,?_,rfl⟩
  all_goals simp [sealedArgs,tailSourceArgs,tailSource2,tailSource1,advanceData,read_put_other,read_put]

end Discv5.PacketEncode.RISCV64
