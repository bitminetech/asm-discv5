import Proofs.Discv5ShellOpenRISCV64LinuxEndpointCall
import Equal.Discv5ShellEndpointLinuxRISCV64

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc link)

set_option maxRecDepth 15000

local notation "EG" => Discv5.ShellEndpoint.LinuxRISCV64.GPR

theorem endpointScriptKnown {place : Discv5.ShellEndpoint.LinuxRISCV64.Placement}
    {base src dst stop : Address} {initial s t : Machine}
    {events : List Discv5.ShellEndpoint.LinuxRISCV64.Footprint}
    (script : Discv5.ShellEndpoint.LinuxRISCV64.Script place base src dst stop initial s events t)
    (existsBefore : ∃ rf, Discv5.ShellEndpoint.LinuxRISCV64.agrees s rf) :
    ∃ rf, Discv5.ShellEndpoint.LinuxRISCV64.agrees t rf := by
  induction script with
  | done => exact existsBefore
  | next _ _ _ _ _ _ _ _ step _ ih => exact ih ⟨_, step.known⟩

theorem endpointRegisters {s t : Machine} {rf : Registers}
    (known : agrees s rf) (kept : Discv5.ShellEndpoint.LinuxRISCV64.Kept s t)
    (native : ∃ inner, Discv5.ShellEndpoint.LinuxRISCV64.agrees t inner) :
    ∃ out, agrees t out ∧
      out .stack = rf .stack ∧ out .s1 = rf .s1 ∧ out .s2 = rf .s2 ∧ out .s3 = rf .s3 ∧ out .s4 = rf .s4 := by
  obtain ⟨inner, live⟩ := native
  let out : Registers := fun g => match g with
    | .zero => inner .zero | .ra => inner .ra | .t0 => inner .t0 | .t1 => inner .t1
    | .t2 => inner .t2 | .t3 => inner .t3 | .t4 => inner .t4 | .a0 => inner .a0 | .a1 => inner .a1
    | _ => rf g
  refine ⟨out, ?_, rfl, rfl, rfl, rfl, rfl⟩
  intro g
  cases g
  all_goals first
    | exact live .zero | exact live .ra | exact live .t0 | exact live .t1 | exact live .t2
    | exact live .t3 | exact live .t4 | exact live .a0 | exact live .a1
    | (apply (kept.registers _ rfl).trans; first
       | exact known .stack | exact known .s1 | exact known .a2 | exact known .a3
       | exact known .a4 | exact known .a5 | exact known .a7 | exact known .s2
       | exact known .s3 | exact known .s4 | exact known .s5 | exact known .s6 | exact known .t6)

theorem endpointKept {place : Placement} {ep : UDPEndpoint} {initial before after : Machine} (entry : Entry place ep initial)
    (child : Discv5.ShellEndpoint.LinuxRISCV64.Kept before after)
    (memory : ∀ a, ¬Discv5.ShellEndpoint.LinuxRISCV64.Owned (endpointPlacement place before)
      (endpointPointer initial) a → after.mem[a.toNat]? = before.mem[a.toNat]?) :
    Kept place initial before after := by
  refine ⟨?_, ?_, child.tags, child.output, child.counter, child.choice⟩
  · intro r outside
    apply child.registers r
    cases r <;> first | rfl | contradiction
  · intro a outside
    apply memory a
    rintro ⟨v, inside, alias⟩
    exact outside ⟨v, endpointWrite entry inside, alias⟩

theorem SavedFrame.afterEndpoint {place : Placement} {ep : UDPEndpoint} {initial before after : Machine} {original : Registers}
    (entry : Entry place ep initial) (saved : SavedFrame place initial before original)
    (memory : ∀ a, ¬Discv5.ShellEndpoint.LinuxRISCV64.Owned (endpointPlacement place before)
      (endpointPointer initial) a → after.mem[a.toNat]? = before.mem[a.toNat]?) :
    SavedFrame place initial after original := by
  intro i
  apply (saved i).transfer
  intro k hk
  apply memory
  rintro ⟨v, inside, alias⟩
  have limit := i.isLt
  have fits : 8 * i.val + 8 ≤ 208 := by omega
  have stack := region_span (entry.valid (frame initial) (by simp [writableRegions]))
    (offset := 8 * i.val) (width := 8) fits k hk
  have dst := endpointInside entry inside
  have apart : v ≠ (frame initial).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 k :=
    fun eq => entry.distinctScratch _ stack (eq ▸ dst)
  exact entry.scratchAliases _ _ (endpointWrite entry inside)
    ⟨frame initial, by simp [writableRegions], stack⟩ apart alias


end Discv5.ShellOpen.RISCV64.Linux
