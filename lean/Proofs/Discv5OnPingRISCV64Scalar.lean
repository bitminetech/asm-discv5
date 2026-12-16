import Proofs.Discv5OnPingRISCV64Read

namespace Discv5.OnPing.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {p : Placement} {s : Machine} {base stop work state seq endpoint port : Address}

def sequenceCall (base state seq : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 25) .x5 state
  let u := advanceData t (sitePC base 26) .x11 seq
  called u (childPC base .scalar) (sitePC base 27)

def sequenceEvents (base work state : Address) : List Access :=
  [observe (sitePC base 24) (siteAt 24) (work+8#64),observe (sitePC base 25) (siteAt 25) (state+104#64),mark base 26]

theorem sequence_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 24))
    (arg : s.regs.get? .x26 = some work)
    (grant0 : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (work+8#64))
    (word0 : mappedBytes (view p s) (work+8#64) 8 = state)
    (grant1 : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (state+104#64))
    (word1 : mappedBytes (view p s) (state+104#64) 8 = seq)
    (aligned : Sail.BitVec.access (childPC base .scalar) 0 = 0#1) :
    BodyReplay base stop s (sequenceEvents base work state)
      (sequenceCall base state seq s) ∧ Kept s (sequenceCall base state seq s) := by
  let t := advanceData s (sitePC base 25) .x5 state
  let u := advanceData t (sitePC base 26) .x11 seq
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 := read24 (region s (.refl s) rfl) pc arg
    (grant0 _ (kept_put (.refl s) .nextPC _ rfl) rfl) word0
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have reg : t.regs.get? .x5 = some state := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have r1 := read25 (region t kt rfl) (read_put _ _ _) reg
    (grant1 _ (kept_put kt .nextPC _ rfl) rfl) word1
  have jump : BodyReplay base stop u [mark base 26] (sequenceCall base state seq s) :=
    call (region _ ku rfl) 26 27 (read_put _ _ _) .scalar (-11408) rfl rfl rfl aligned
      (region _ (kept_put ku .nextPC _ rfl) rfl).compressed
  exact ⟨r0.append (r1.append jump),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def portCall (base port : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 35) .x11 port
  called t (childPC base .scalar) (sitePC base 36)

def portEvents (base endpoint : Address) : List Access :=
  [observe (sitePC base 34) (siteAt 34) (endpoint+0#64),mark base 35]

theorem port_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 34))
    (arg : s.regs.get? .x18 = some endpoint)
    (grant0 : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (endpoint+0#64))
    (word0 : mappedBytes (view p s) (endpoint+0#64) 8 = port)
    (aligned : Sail.BitVec.access (childPC base .scalar) 0 = 0#1) :
    BodyReplay base stop s (portEvents base endpoint)
      (portCall base port s) ∧ Kept s (portCall base port s) := by
  let t := advanceData s (sitePC base 35) .x11 port
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 := read34 (region s (.refl s) rfl) pc arg
    (grant0 _ (kept_put (.refl s) .nextPC _ rfl) rfl) word0
  have jump : BodyReplay base stop t [mark base 35] (portCall base port s) :=
    call (region _ kt rfl) 35 36 (read_put _ _ _) .scalar (-11438) rfl rfl rfl aligned
      (region _ (kept_put kt .nextPC _ rfl) rfl).compressed
  exact ⟨r0.append jump,kept_put (kept_put (kept_put kt .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.OnPing.RISCV64
