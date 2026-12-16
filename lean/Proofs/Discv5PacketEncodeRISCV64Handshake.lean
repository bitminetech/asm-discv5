import Proofs.Discv5PacketEncodeRISCV64Dispatch

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData view)
open Discv5.SetEndpoint.RISCV64 (branchTaken)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {linked : LinkedImage} {p : Placement} {base stop : Address} {s t : Machine}

theorem unsigned_below (a b : Address) : branchTaken .BLTU a b = decide (a < b) := by
  simp [branchTaken,zopz0zI_u,Sail.BitVec.toNatInt,BitVec.lt_def] <;> omega

def recordCount (s : Machine) (base n : Address) :=
  advanceData s (base+74#64) .x5 n
def limit (s : Machine) (base n : Address) :=
  advanceData (recordCount s base n) (base+78#64) .x17 300#64

def handshakeState (s : Machine) (base n : Address) :=
  let b := limit s base n
  if 300#64 < n then branchState b (base+496#64)
  else advanceData (branchState b (base+82#64)) (base+86#64) .x5 (n+131#64)

def handshakeTrace (linked : LinkedImage) (s : Machine) (base n : Address) :=
  let a := recordCount s base n
  let b := limit s base n
  let first := [(s,siteAt linked 29),(a,siteAt linked 30),(b,siteAt linked 31)]
  if 300#64 < n then first else first ++ [(branchState b (base+82#64),siteAt linked 32)]

theorem handshake_path (region : RouteReady linked p s base stop) (prior : Routing s t)
    {head n : Address}
    (pc : t.regs.get? .PC = some (sitePC linked base 29))
    (header : t.regs.get? .x9 = some head)
    (readable : ∀ u, Routing s u → WordRead p u (head+216#64))
    (loaded : mappedBytes (view p t) (head+216#64) 8 = n) :
    let u := handshakeState t base n
    BodyReplay linked base stop t (handshakeTrace linked t base n) u ∧
    u.regs.get? .PC = some (sitePC linked base (if 300#64 < n then 158 else 33)) ∧ Routing s u := by
  let a := recordCount t base n
  let b := limit t base n
  let c := branchState b (base+82#64)
  have pa : Routing s a := .data prior _ .x5 _ (by decide)
  have pb : Routing s b := .data pa _ .x17 _ (by decide)
  have pc' : Routing s c := .branch pb _
  have s29 : BodyReplay linked base stop t [(t,siteAt linked 29)] a := by
    have run := load_dword (region _ prior) 29 pc (.Regidx 9) (.Regidx 5) 216 head
      rfl header (readable _ (.next prior _))
    have value : mappedBytes (view p t) (head+(216 : BitVec 12).signExtend 64) 8 = n := loaded
    dsimp only at run
    rw [value,registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have s30 : BodyReplay linked base stop a [(a,siteAt linked 30)] b := by
    have run := add_register_immediate (region _ pa) 30 (read_put _ _ _) (.Regidx 0) (.Regidx 17) 300 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have count : b.regs.get? .x5 = some n := by
    simp [b,limit,recordCount,advanceData,read_put_other,read_put]
  have bound : b.regs.get? .x17 = some 300#64 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have s31 := branch_path region pb 31 158 32 (read_put _ _ _) (.Regidx 17) (.Regidx 5) 418 .BLTU
    rfl 300#64 n bound count _ (unsigned_below _ _) rfl rfl
  dsimp only [handshakeState,handshakeTrace]
  by_cases large : 300#64 < n
  · simp only [if_pos large]
    rw [decide_eq_true large] at s31
    exact ⟨s29.append (s30.append s31),read_put _ _ _,.branch pb _⟩
  simp only [if_neg large]
  rw [decide_eq_false large] at s31
  have count' : c.regs.get? .x5 = some n := by
    simp [c,branchState,read_put_other,count]
  have s32 : BodyReplay linked base stop c [(c,siteAt linked 32)]
      (advanceData c (base+86#64) .x5 (n+131#64)) := by
    have run := add_register_immediate (region _ pc') 32 (read_put _ _ _) (.Regidx 5) (.Regidx 5) 131 n rfl count'
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  exact ⟨(s29.append (s30.append s31)).append s32,read_put _ _ _,.data pc' _ .x5 _ (by decide)⟩

theorem handshake_result (s : Machine) (base n : Address) :
    let u := handshakeState s base n
    u.regs.get? .x5 = some (if 300#64 < n then n else n+131#64) ∧ u.mem = s.mem := by
  dsimp only [handshakeState]
  split <;> simp [branchState,limit,recordCount,advanceData,read_put_other,read_put] <;> rfl

end Discv5.PacketEncode.RISCV64
