import ImportedProofs.Discv5ReseedRISCV64.LocalWord

namespace Discv5.Reseed.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LoadBE.RISCV64 (Site)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- One local instruction has a proven image location, decoded scalar effect,
and granted accesses. External call instructions use the separate linked handoff. -/
structure LocalAt (which : LinkedImage) (base : Addr) (s : CPU) (site : Site)
    (op : Op) : Prop where
  member : site ∈ sites which
  pc : s.pc = base + BitVec.ofNat 64 site.offset
  image : WrapperLoaded which base s.mem
  scalar : scalarOp site.instr = some op
  executable : WrapperFetchPermission s
  aligned : s.pc.toNat % 2 = 0
  valid : validOperands op = true
  permissions : ∀ a ∈ op.accesses s, a.permitted s.mem = true

inductive LocalPath (which : LinkedImage) (base : Addr) : CPU → List Site → CPU → Prop
  | nil (s) : LocalPath which base s [] s
  | cons {s out site tail op} (step : LocalAt which base s site op)
      (rest : LocalPath which base ((⟨op, site.encoding.width⟩ : Instruction).step s) tail out) :
      LocalPath which base s (site :: tail) out

/-- Every projected instruction is executed by the same pinned Sail fetch,
decode and retire path. The observations record each actual fetched AST. -/
inductive NativeLocalPath : RegisterMachine → List instruction → RegisterMachine → Prop
  | nil (s) : NativeLocalPath s [] s
  | cons {s mid out ast rest} (step : stepScalar.run s = .ok (some ast) mid)
      (tail : NativeLocalPath mid rest out) : NativeLocalPath s (ast :: rest) out

theorem LocalPath.native {which : LinkedImage} {base : Addr} {s out initial : CPU}
    {sites : List Site} (path : LocalPath which base s sites out)
    {layout : TranslatedMemory} {m entered : RegisterMachine}
    (platform : VirtualSHAPlatform layout entered initial)
    (view : VirtualState layout m s)
    (system : SystemRegistersAgree entered m)
    (permissions : SamePermission initial s)
    (owned : RAMFrame layout.owned entered m) :
    ∃ final, NativeLocalPath m (sites.map (·.instr)) final ∧ VirtualState layout final out ∧
      SystemRegistersAgree m final ∧ RAMFrame layout.owned m final := by
  induction path generalizing m with
  | nil => exact ⟨m,.nil _,view,fun _ _ => rfl,RAMFrame.refl _ _⟩
  | @cons s out site tail op first rest ih =>
    obtain ⟨fetch, data⟩ := platform.ram m s system permissions owned view
    have word := fetchWord first.member first.image
    rw [← first.pc] at word
    obtain ⟨mid, ran, state, stable, frame,_⟩ := retireLocal first.member first.scalar view
      (platform.decode m system) fetch first.aligned first.executable word first.valid
      (platform.decode _ (system.trans (SystemRegistersAgree.setNextPC m _))) (data _) first.permissions
    obtain ⟨final, native, endState, endSystem, endFrame⟩ := ih state (system.trans stable)
      (fun p => (permissions p).trans (step_keeps_permissions _ _ p)) (owned.trans frame)
    exact ⟨final, .cons ran native, endState, stable.trans endSystem, frame.trans endFrame⟩

end Discv5.Reseed.RISCV64
