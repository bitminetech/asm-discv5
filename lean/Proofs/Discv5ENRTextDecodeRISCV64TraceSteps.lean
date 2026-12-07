import Proofs.Discv5ENRTextDecodeRISCV64TraceCore
import Proofs.Discv5ENRTextDecodeRISCV64Ingress

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem site_width : ∀ i : Fin 121, instructionWidth (siteAt i).offset = (siteAt i).encoding.width := by
  decide +kernel

theorem RunsFor.step_at_end {base : Address} {s t u : Machine} {n : Nat}
    (earlier : RunsFor base n s t) (later : RunsFor base (n+1) s u) :
    (retireWithin base).run t = .ok true u := by
  cases later with
  | snoc previous last =>
    have same := previous.deterministic earlier
    exact same ▸ last

theorem ObservedSteps.append {base : Address} {s t u : Machine} {left right : List PublicAccess}
    (earlier : ObservedSteps base s left t) (later : ObservedSteps base t right u) :
    ObservedSteps base s (left ++ right) u := by
  induction later with
  | done => simpa only [List.append_nil] using earlier
  | snoc _ pc inside recorded native ih =>
    rw [← List.append_assoc]
    exact .snoc ih pc inside recorded native

theorem one_observed {p : Placement} {s t : Machine} {base : Address} (i : Fin 121)
    (boundary : ExecutionBoundary p s base) (pc : s.regs.get? .PC = some (sitePC base i))
    (step : (retireWithin base).run s = .ok true t) :
    ObservedSteps base s [scalarAccess s (sitePC base i) (siteAt i).encoding.width (siteAt i).scalar] t := by
  let event := scalarAccess s (sitePC base i) (siteAt i).encoding.width (siteAt i).scalar
  have logged := observe_site boundary (site_mem i) rfl pc
  have eventPC : event.pc = sitePC base i := by unfold event; cases (siteAt i).scalar <;> rfl
  obtain ⟨⟨actual,actualPC,inside⟩,native⟩ := retireWithin_sound step
  have same := Option.some.inj (actualPC.symm.trans pc)
  cases same
  have pc' : s.regs.get? .PC = some event.pc := by rw [eventPC]; exact pc
  have inside' : (textRegion base).Contains event.pc := by rw [eventPC]; exact inside
  have logged' : observeFetched s event.pc = some event := by rw [eventPC]; exact logged
  exact .snoc (.done s) pc' inside' logged' native

theorem scalar_read_event {s : Machine} {base : Address} {i : Fin 121}
    {src : GPR} {dst : regidx} {imm : BitVec 12} {value : Address} {unsigned : Bool} {width : Nat}
    (opcode : (siteAt i).scalar = .LOAD (imm,src.index,dst,unsigned,width))
    (known : src.get s = some value) :
    scalarAccess s (sitePC base i) (siteAt i).encoding.width (siteAt i).scalar =
      dataReadEvent base (siteAt i).offset (value + imm.signExtend 64) width := by
  unfold dataReadEvent pcEvent sitePC
  rw [site_width,opcode]
  unfold scalarAccess observeAddress
  dsimp only
  rw [GPR.run_get s src value known] <;> rfl

theorem scalar_write_event {s : Machine} {base : Address} {i : Fin 121}
    {src : regidx} {dst : GPR} {imm : BitVec 12} {value : Address} {width : Nat}
    (opcode : (siteAt i).scalar = .STORE (imm,src,dst.index,width))
    (known : dst.get s = some value) :
    scalarAccess s (sitePC base i) (siteAt i).encoding.width (siteAt i).scalar =
      dataWriteEvent base (siteAt i).offset (value + imm.signExtend 64) width := by
  unfold dataWriteEvent pcEvent sitePC
  rw [site_width,opcode]
  unfold scalarAccess observeAddress
  dsimp only
  rw [GPR.run_get s dst value known] <;> rfl

def noDataAccess : instruction → Bool
  | .LOAD _ | .STORE _ => false
  | _ => true

theorem one_plain {p : Placement} {s t : Machine} {base : Address} (i : Fin 121)
    (boundary : ExecutionBoundary p s base) (pc : s.regs.get? .PC = some (sitePC base i))
    (step : (retireWithin base).run s = .ok true t)
    (plain : noDataAccess (siteAt i).scalar = true) :
    ObservedSteps base s [pcEvent base (siteAt i).offset] t := by
  have seen := one_observed i boundary pc step
  have noData :
      scalarAccess s (sitePC base i) (siteAt i).encoding.width (siteAt i).scalar =
        pcEvent base (siteAt i).offset := by
    unfold pcEvent sitePC
    rw [site_width]
    cases code : (siteAt i).scalar <;> (first | rfl | simp [code,noDataAccess] at plain)
  rw [noData] at seen
  exact seen

end Discv5.ENRTextDecode.RISCV64
