import Proofs.Discv5ShellReceiveRISCV64LinuxPublicBase
import Proofs.Discv5ShellReceiveRISCV64LinuxEndpointGeometry
import Equal.Discv5ShellEndpointLinuxRISCV64
import Proofs.Discv5ShellReceiveRISCV64LinuxPeer

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc link)

local notation "EndpointEntry" => Discv5.ShellEndpoint.LinuxRISCV64.Entry
local notation "EndpointPeer" => Discv5.ShellEndpoint.LinuxRISCV64.Peer
local notation "EndpointStable" => Discv5.ShellEndpoint.LinuxRISCV64.Stable
local notation "EndpointCode" => Discv5.ShellEndpoint.LinuxRISCV64.code
local notation "EndpointInput" => Discv5.ShellEndpoint.LinuxRISCV64.input
local notation "EndpointOutput" => Discv5.ShellEndpoint.LinuxRISCV64.output
local notation "EndpointSource" => Discv5.ShellEndpoint.LinuxRISCV64.source
local notation "EndpointDestination" => Discv5.ShellEndpoint.LinuxRISCV64.destination
local notation "EndpointCompleted" => Discv5.ShellEndpoint.LinuxRISCV64.Completed
local notation "EndpointReplay" => Discv5.ShellEndpoint.LinuxRISCV64.Replay
local notation "EndpointOwned" => Discv5.ShellEndpoint.LinuxRISCV64.Owned
local notation "endpointImageBytes" => Discv5.ShellEndpoint.LinuxRISCV64.imageBytes


private def EndpointVisible (place : Placement) (owner s : Machine) : Prop :=
  (∀ p, ¬place.ordinary p → ¬EventBacking place owner p) ∧
  (∀ v, Discv5.ShellEndpoint.LinuxRISCV64.leased (EndpointSource s) (pc s) v →
    ¬EventBacking place owner (place.backing v))

private theorem endpointVisible {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner s : Machine} (entry : Entry place table socket deadline owner)
    (start : pc s = endpointBase (pc owner)) (checked : EndpointEntry (endpointPlacement place s) s)
    (read : readLoan place owner (readGPR s (r 10)) 24) : EndpointVisible place owner s := by
  refine ⟨?_, ?_⟩
  · intro p metadata
    rintro ⟨v, inside, same⟩
    exact metadata (same ▸ entry.ordinaryBacking v ⟨_, by simp [writableRegions], inside⟩)
  · intro v leased
    rcases leased with code | input
    · change (EndpointCode (pc s)).Contains v at code
      rw [start] at code
      exact protectedVisible entry (endpointStableCode code)
    · obtain ⟨src, _⟩ := endpointArgRegs checked
      rw [src] at read
      obtain ⟨i, hi, address⟩ := region_offset_exists checked.inputExtent input
      exact address ▸ readVisible entry (read i hi).1

private theorem endpointPublicEntry {place : Placement} {owner s : Machine} {live : RAM}
    (entry : EndpointEntry (endpointPlacement place s) s)
    (visible : EndpointVisible place owner s)
    (same : SameRAM (EventBacking place owner) s.mem live) :
    EndpointEntry (endpointPlacement place {s with mem := live}) {s with mem := live} := by
  have stable (t : Machine)
      (updated : EndpointStable (endpointPlacement place {s with mem := live}) (pc s) (EndpointSource s) {s with mem := live} t) :
      EndpointStable (endpointPlacement place s) (pc s) (EndpointSource s) s t := by
    refine ⟨⟨updated.1.registers, updated.1.tags, updated.1.output, updated.1.counter, updated.1.choice⟩,
      (show MetadataFrame place.ordinary s {s with mem := live} from fun p metadata => (same p (visible.1 p metadata)).symm).trans updated.2.1, ?_⟩
    intro p leased
    exact (updated.2.2 p leased).trans ((same _ (visible.2 p leased)).symm)
  have codeExtent : (EndpointCode (pc s)).Valid := entry.width
  refine {entry with
    image := ?_
    boundary := {entry.boundary with
      profile := fun t ok => entry.boundary.profile t (stable t ok)
      fetchRAM := ?_
      dataRAM := ?_
      storeRAM := fun t ok p w sizes align grant => entry.boundary.storeRAM t (stable t ok) p w sizes align grant
      unmasked := fun t ok p inside => entry.boundary.unmasked t (stable t ok) p inside
      dataProfile := fun t ok => entry.boundary.dataProfile t (stable t ok) }}
  · intro t ok p w sizes grant
    have before := entry.boundary.fetchRAM t (stable t ok) p w sizes grant
    have bytes : mappedBytes (memoryView place {s with mem := live}) p w = mappedBytes (memoryView place s) p w :=
      mappedChildren (fun i hi => (same _ (visible.2 _ (.inl (grant i hi)))).symm)
    exact ⟨before.1, bytes ▸ before.2⟩
  · intro t ok p w sizes align grant
    have before := entry.boundary.dataRAM t (stable t ok) p w sizes align grant
    have bytes : mappedBytes (memoryView place {s with mem := live}) p w = mappedBytes (memoryView place s) p w :=
      mappedChildren (fun i hi => (same _ (visible.2 _ (.inr (grant i hi)))).symm)
    exact ⟨before.1, bytes ▸ before.2⟩
  · intro i hi
    have fits : i < (EndpointCode (pc s)).size := Nat.lt_of_lt_of_le hi
      (show Discv5.ShellEndpoint.LinuxRISCV64.imageBytes.length ≤ 140 from by decide +kernel)
    have bound := offset_in_region codeExtent fits
    have exposed := visible.2 _ (.inl bound)
    change ¬EventBacking place owner (place.backing (pc s + BitVec.ofNat 64 i)) at exposed
    change live[(place.backing (pc s + BitVec.ofNat 64 i)).toNat]?.getD 0 = _
    rw [← same _ exposed]
    exact entry.image i hi


private theorem endpointBetween {place : Placement} {owner child left right : Machine}
    (visible : EndpointVisible place owner child) (same : PublicView (EventBacking place owner) left right) :
    EndpointStable (endpointPlacement place child) (pc child) (EndpointSource child) left right := by
  refine ⟨?_, fun p metadata => (same.2 p (visible.1 p metadata)).symm,
    fun v lease => (same.2 _ (visible.2 v lease)).symm⟩
  have regs := congrArg (fun m : Machine => m.regs) same.1
  exact ⟨fun r _ => congrArg (fun m => m.get? r) regs.symm,
    (congrArg (fun m : Machine => m.tags) same.1).symm, (congrArg (fun m : Machine => m.sailOutput) same.1).symm,
    (congrArg (fun m : Machine => m.cycleCount) same.1).symm, (congrArg (fun m : Machine => m.choiceState) same.1).symm⟩

end Discv5.ShellReceive.RISCV64.Linux

namespace Discv5.ShellEndpoint.LinuxRISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellReceive.RISCV64.Linux (PublicView SameRAM)

private theorem registers_equal {s t : Machine} {rf : Registers}
    (sameS : agrees s rf) (sameT : agrees t rf)
    (pcEq : s.regs.get? .PC = t.regs.get? .PC)
    (nextEq : s.regs.get? .nextPC = t.regs.get? .nextPC)
    (unchanged : ∀ r, volatile r = false → s.regs.get? r = t.regs.get? r) :
    s.regs = t.regs := by
  apply Std.ExtDHashMap.ext_get?
  intro reg
  by_cases kept : volatile reg = false
  · exact unchanged reg kept
  cases reg <;> simp only [volatile, not_true_eq_false] at kept
  all_goals first
    | contradiction
    | exact pcEq
    | exact nextEq
    | exact (sameS .t0).trans (sameT .t0).symm
    | exact (sameS .a0).trans (sameT .a0).symm
    | exact (sameS .t1).trans (sameT .t1).symm
    | exact (sameS .t2).trans (sameT .t2).symm
    | exact (sameS .t3).trans (sameT .t3).symm
    | exact (sameS .t4).trans (sameT .t4).symm


private theorem storePreservesPublic {place : Placement} {hidden : Address → Prop} {s t : Machine}
    (same : SameRAM hidden s.mem t.mem) (op : Option Store) :
    SameRAM hidden (storeEffect place s op).mem (storeEffect place t op).mem := by
  cases op with
  | none => exact same
  | some w =>
    exact same.fold (List.range w.width) (fun i => place.backing w.virtual + BitVec.ofNat 64 i)
      (fun i => (w.bytes >>> (8 * i)).setWidth 8)

theorem Script.pairPublic {place : Placement} {hidden : Address → Prop}
    {base p dst stop : Address} {initial s t : Machine} {events : List Footprint}
    (script : Script place base p dst stop initial s events t)
    (env : Environment place base p dst stop initial)
    (compatible : ∀ {l r}, PublicView hidden l r → Stable place base p l r)
    {right : Machine} (pair : PublicView hidden s right) :
    ∃ final, Replay base stop right (events.map (observationAt base)) final ∧ PublicView hidden t final := by
  induction script generalizing right with
  | done => exact ⟨right, .done _, pair⟩
  | @next s t u tail i rf stable known atPC atLink loan grant head rest ih =>
    have leftRegs := congrArg (fun m : Machine => m.regs) pair.1
    change s.regs = right.regs at leftRegs
    have rightKnown : agrees right rf := by rw [← pair.replace]; intro g; have value := known g; cases g <;> exact value
    have rightPC : right.regs.get? .PC = some (sitePC base i) := by rw [← leftRegs]; exact atPC
    obtain ⟨after, step⟩ := at_site env (stable.trans (compatible pair)) i rf rightKnown rightPC atLink loan grant
    have regs := registers_equal head.known step.known (head.pc.trans step.pc.symm)
      (head.next.trans step.next.symm)
      (fun r kept => (head.kept.registers r kept).trans
        ((congrArg (fun m => m.get? r) leftRegs).trans (step.kept.registers r kept).symm))
    have sameTags := congrArg (fun m : Machine => m.tags) pair.1
    change s.tags = right.tags at sameTags
    have tags := head.kept.tags.trans (sameTags.trans step.kept.tags.symm)
    have sameOutput := congrArg (fun m : Machine => m.sailOutput) pair.1
    change s.sailOutput = right.sailOutput at sameOutput
    have output := head.kept.output.trans (sameOutput.trans step.kept.output.symm)
    have sameCounter := congrArg (fun m : Machine => m.cycleCount) pair.1
    change s.cycleCount = right.cycleCount at sameCounter
    have counter := head.kept.counter.trans (sameCounter.trans step.kept.counter.symm)
    have sameChoice := congrArg (fun m : Machine => m.choiceState) pair.1
    change s.choiceState = right.choiceState at sameChoice
    have choice := head.kept.choice.trans (sameChoice.trans step.kept.choice.symm)
    have view : PublicView hidden t after := by
      refine ⟨?_, ?_⟩
      · cases t; cases after; simp_all
      · rw [head.memory, step.memory]
        exact storePreservesPublic pair.2 _
    obtain ⟨final, ran, same⟩ := ih view
    exact ⟨final, step.replay.append ran, same⟩

end Discv5.ShellEndpoint.LinuxRISCV64

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc link)

theorem endpointPublic {place : Placement} {table : DescriptorTable} {socket : Socket} {deadline : UInt64}
    {owner s t : Machine} {events : List Discv5.ShellEndpoint.LinuxRISCV64.Observation}
    (entry : Entry place table socket deadline owner)
    (start : pc s = endpointBase (pc owner)) (active : pc s ≠ link owner)
    (returns : link s = pc owner + BitVec.ofNat 64 (endpointCall + 4))
    (checked : Discv5.ShellEndpoint.LinuxRISCV64.Entry (endpointPlacement place s) s)
    (read : readLoan place owner (readGPR s (r 10)) 24)
    (write : writeLoan place owner (readGPR s (r 11)) 32)
    (done : Discv5.ShellEndpoint.LinuxRISCV64.Completed s t events) :
    PublicEdge place owner s t (events.map .endpoint) [] := by
  intro ram live other _ current transcript
  cases transcript
  have visible := endpointVisible entry start checked read
  have rightEntry := endpointPublicEntry checked visible current
  have script := (Discv5.ShellEndpoint.LinuxRISCV64.exact_completed checked done).1.script
  obtain ⟨final, ran, paired⟩ := script.pairPublic checked.environment (endpointBetween visible)
    (show PublicView _ s {s with mem := live} from ⟨rfl, current⟩)
  have done' : Discv5.ShellEndpoint.LinuxRISCV64.Completed {s with mem := live} final events := by
    refine ⟨?_, ?_⟩
    · have eq := (Discv5.ShellEndpoint.LinuxRISCV64.exact_completed checked done).2
      exact eq ▸ ran
    · have regs := congrArg (fun m : Machine => m.regs) paired.1
      change t.regs = final.regs at regs
      rw [← regs]
      exact done.2
  have src : readLoan place {owner with mem := ram} (readGPR {s with mem := live} (r 10)) 24 :=
    (readGPR_setMemory s live (r 10)).symm ▸ read
  have dst : writeLoan place {owner with mem := ram} (readGPR {s with mem := live} (r 11)) 32 :=
    (readGPR_setMemory s live (r 11)).symm ▸ write
  refine ⟨final, [], ?_, rfl, paired⟩
  simpa only [List.append_nil] using
    (Replay.endpoint (s := {s with mem := live}) (place := place) (owner := {owner with mem := ram})
      _ rfl start active returns rightEntry src dst done' (.done _))

end Discv5.ShellReceive.RISCV64.Linux
