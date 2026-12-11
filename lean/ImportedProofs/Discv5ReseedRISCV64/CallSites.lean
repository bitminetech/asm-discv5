import ImportedProofs.Discv5ReseedRISCV64.LocalWord

namespace Discv5.Reseed.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LoadBE.RISCV64 (Encoding Site)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

inductive Child
  | copy | sha
  deriving DecidableEq

def callSite (which : LinkedImage) (child : Child) : Site :=
  match which, child with
  | .runner, .copy => runnerCopy[0]
  | .runner, .sha => runnerSha[0]
  | .node, .copy => nodeCopy[0]
  | .node, .sha => nodeSha[0]

def callImmediate (which : LinkedImage) (child : Child) : BitVec 21 :=
  match which, child with
  | _, .copy => -844
  | .runner, .sha => 16506
  | .node, .sha => 17690

def childOffset (which : LinkedImage) (child : Child) : Addr :=
  match which, child with
  | _, .copy => -768
  | .runner, .sha => 16592
  | .node, .sha => 17776

def continuation (child : Child) : Addr := match child with
  | .copy => 80
  | .sha => 90

theorem call_site_linked (which : LinkedImage) (child : Child) :
    callSite which child ∈ sites which ∧
    (callSite which child).instr = .JAL (callImmediate which child, .Regidx 1) ∧
    (callSite which child).encoding.width = 4 ∧
    BitVec.ofNat 64 (callSite which child).offset + (callImmediate which child).signExtend 64 =
      childOffset which child ∧
    BitVec.ofNat 64 (callSite which child).offset + 4#64 = continuation child := by
  cases which <;> cases child <;> constructor
  all_goals first
    | exact ⟨rfl, rfl, rfl, rfl⟩
    | simp [sites, callSite, runnerCopy, runnerSha, nodeCopy, nodeSha]

def callState (which : LinkedImage) (child : Child) (base : Addr) (s : CPU) : CPU :=
  { (s.put 1 (base + continuation child)) with pc := base + childOffset which child }

theorem enterChild {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (which : LinkedImage) (child : Child) (base : Addr)
    (atSite : s.pc = base + BitVec.ofNat 64 (callSite which child).offset)
    (loaded : WrapperLoaded which base s.mem) (view : VirtualState layout m s)
    (profile : UserDecodeProfile m) (authority : FetchAuthority layout m s)
    (executable : WrapperFetchPermission s)
    (even : s.pc.toNat % 2 = 0) (evenDest : (base + childOffset which child).toNat % 2 = 0) :
    ∃ out, stepScalar.run m = .ok (some (callSite which child).instr) out ∧
      VirtualState layout out (callState which child base s) ∧
      SystemRegistersAgree m out ∧ out.mem = m.mem ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  obtain ⟨member, form, width, dest, ret⟩ := call_site_linked which child
  have word := fetchWord member loaded
  rw [← atSite] at word
  obtain ⟨fetched, parsed⟩ := localFetched member view profile authority even executable word
  have next : s.pc + (callImmediate which child).signExtend 64 = base + childOffset which child := by
    rw [atSite, BitVec.add_assoc, dest]
  have aligned : Sail.BitVec.access (s.pc + (callImmediate which child).signExtend 64) 0 = 0#1 := by
    rw [next]
    exact halfwordAddress _ evenDest
  have returnAddress : (s.advance 4).pc = base + continuation child := by
    change s.pc + 4#64 = _
    rw [atSite, BitVec.add_assoc, ret]
  obtain ⟨out, retired, regs, mem, stable, effects⟩ := retireDirectCall m s view.regs
    (callImmediate which child) _ profile.misa (by decide) aligned
  rw [returnAddress, next] at regs
  rw [width, form] at parsed
  refine ⟨out, ?_, ⟨?_, ?_⟩, stable, mem, RAMFrame.same mem, effects⟩
  · rw [form]
    exact stepScalar_of_fetch fetched parsed (run_currentlyEnabled_zca m profile.misa) retired
  · exact ⟨regs.pc, regs.gprs⟩
  · intro a seen
    rw [mem]
    exact view.ram a seen

end Discv5.Reseed.RISCV64
