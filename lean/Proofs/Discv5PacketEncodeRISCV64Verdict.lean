import Proofs.Discv5PacketEncodeRISCV64Preflight

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)

set_option maxRecDepth 36000
set_option maxHeartbeats 3300000

def WriteReady (t : Machine) (header total : Address) : Prop :=
  t.regs.get? .x23 = some header ∧ t.regs.get? .x24 = some total

def Verdict (linked : LinkedImage) (base : Address) (t : Machine) (flag n message cap : Address) : Prop :=
  landing (t.regs.get? .PC = some (sitePC linked base 158)) (t.regs.get? .x10 = some 1#64)
    (WriteReady t) flag n message cap

theorem sizing_values (linked : LinkedImage) (base : Address) (s : Machine)
    (flag len message cap : Address) :
    let t := sizingState linked base s flag len message cap
    WriteReady t (len+39#64) (bytesNeeded flag len message) ∧
    (¬1280#64 < bytesNeeded flag len message → t.regs.get? .x10 = some 1#64) := by
  let a := headerState linked base s len flag
  let b := totalState a base flag (len+39#64) message
  let total := bytesNeeded flag len message
  let c := limitState linked base b total
  obtain ⟨head,start,_⟩ := header_result linked base s len flag
  obtain ⟨size,h,_⟩ := total_result a base flag (len+39#64) message start
  obtain ⟨l24,l23,_⟩ := limit_result linked base b total
  have ready : WriteReady c (len+39#64) total := ⟨l23.trans (h.trans head),l24.trans size⟩
  dsimp only [sizingState]
  split
  · rename_i large
    exact ⟨ready,fun ok => False.elim (ok large)⟩
  · obtain ⟨status,r24,r23,_⟩ := capacity_result linked base c cap total
    exact ⟨⟨r23.trans ready.1,r24.trans ready.2⟩,fun _ => status⟩

theorem preflight_verdict (linked : LinkedImage) (base : Address) (s : Machine) (flag n message cap : Address)
    (pc : (preflightState linked base s flag n message cap).regs.get? .PC =
      some (sitePC linked base (preflightSite flag n message cap))) :
    Verdict linked base (preflightState linked base s flag n message cap) flag n message cap := by
  let t := authState linked base s flag n
  unfold Verdict preflightState landing
  unfold preflightState preflightSite landing at pc
  cases accepted : authWord flag n with
  | none => rw [accepted] at pc; exact pc
  | some len =>
    obtain ⟨ready,status⟩ := sizing_values linked base t flag len message cap
    dsimp only
    split
    · rename_i tooLong
      simp only [accepted,if_pos tooLong] at pc
      exact pc
    · rename_i fits
      split
      · exact status fits
      · split
        · exact status fits
        · exact ready

end Discv5.PacketEncode.RISCV64
