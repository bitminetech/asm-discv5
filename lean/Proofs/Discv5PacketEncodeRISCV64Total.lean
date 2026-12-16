import Proofs.Discv5PacketEncodeRISCV64Header

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData view)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {linked : LinkedImage} {p : Placement} {base stop : Address} {s t : Machine}

def messageSize (s : Machine) (base n : Address) :=
  advanceData s (base+102#64) .x5 n
def withTag (s : Machine) (base n : Address) :=
  advanceData (messageSize s base n) (base+104#64) .x5 (n+16#64)
def withMessage (s : Machine) (base header n : Address) :=
  advanceData (withTag s base n) (base+106#64) .x24 (header+(n+16#64))

def totalState (s : Machine) (base flag header n : Address) :=
  if flag = 1#64 then s else withMessage s base header n

def totalTrace (linked : LinkedImage) (s : Machine) (base flag n : Address) :=
  if flag = 1#64 then [] else
    [(s,siteAt linked 37),(messageSize s base n,siteAt linked 38),(withTag s base n,siteAt linked 39)]

theorem total_path (region : RouteReady linked p s base stop) (prior : Routing s t)
    {msg header flag n : Address}
    (pc : t.regs.get? .PC = some (sitePC linked base (if flag = 1#64 then 40 else 37)))
    (source : s.regs.get? .x20 = some msg)
    (length : t.regs.get? .x24 = some header)
    (readable : flag ≠ 1#64 → ∀ u, Routing s u → WordRead p u (msg+16#64))
    (loaded : flag ≠ 1#64 → mappedBytes (view p t) (msg+16#64) 8 = n) :
    let u := totalState t base flag header n
    BodyReplay linked base stop t (totalTrace linked t base flag n) u ∧
    u.regs.get? .PC = some (sitePC linked base 40) ∧ Routing s u := by
  by_cases ch : flag = 1#64
  · simp only [totalTrace,totalState,if_pos ch] at pc ⊢
    exact ⟨.done _,pc,prior⟩
  simp only [totalTrace,totalState,if_neg ch] at pc ⊢
  let a := messageSize t base n
  let b := withTag t base n
  have pa : Routing s a := .data prior _ .x5 _ (by decide)
  have pb : Routing s b := .data pa _ .x5 _ (by decide)
  have s37 : BodyReplay linked base stop t [(t,siteAt linked 37)] a := by
    have run := load_dword (region _ prior) 37 pc (.Regidx 20) (.Regidx 5) 16 msg
      rfl ((prior.keeps .x20 (by decide)).trans source) (readable ch _ (.next prior _))
    have value : mappedBytes (view p t) (msg+(16 : BitVec 12).signExtend 64) 8 = n := loaded ch
    dsimp only at run
    rw [value,registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have s38 : BodyReplay linked base stop a [(a,siteAt linked 38)] b := by
    have count : a.regs.get? .x5 = some n :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := add_register_immediate (region _ pa) 38 (read_put _ _ _) (.Regidx 5) (.Regidx 5) 16 n rfl count
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have s39 : BodyReplay linked base stop b [(b,siteAt linked 39)] (withMessage t base header n) := by
    have count : b.regs.get? .x5 = some (n+16#64) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have first : b.regs.get? .x24 = some header := by
      simp [b,withTag,messageSize,advanceData,read_put_other,length]
    have run := add_registers (region _ pb) 39 (read_put _ _ _) (.Regidx 5) (.Regidx 24)
      (.Regidx 24) header (n+16#64) rfl first count
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  exact ⟨s37.append (s38.append s39),read_put _ _ _,.data pb _ .x24 _ (by decide)⟩

theorem total_result (s : Machine) (base flag header n : Address)
    (length : s.regs.get? .x24 = some header) :
    let u := totalState s base flag header n
    u.regs.get? .x24 = some (wireTotal flag header n) ∧ u.regs.get? .x23 = s.regs.get? .x23 ∧
    u.mem = s.mem := by
  dsimp only [totalState,wireTotal]
  split
  · exact ⟨length,rfl,rfl⟩
  · simp [withMessage,withTag,messageSize,advanceData,read_put_other,read_put]; rfl

end Discv5.PacketEncode.RISCV64
