import ImportedProofs.Secp256k1Sign.RecordChangeRouteRISCV64

namespace Discv5.RecordChange.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 4400000
set_option maxRecDepth 40000

structure Pointers (s t : CPU) : Prop where
  root : t.reg 18 = s.reg 18
  tmp : t.reg 19 = s.reg 19
  scratch : t.reg 26 = s.reg 26

theorem Pointers.trans {s t u : CPU} (a : Pointers s t) (b : Pointers t u) : Pointers s u :=
  ⟨b.root.trans a.root,b.tmp.trans a.tmp,b.scratch.trans a.scratch⟩

theorem entry_pointers (base : Addr) (s : CPU) :
    Pointers s (entryState .entry base (applyArgs entryArgs s)) := by
  constructor
  all_goals simp (config := {decide := true}) [entryState,applyArgs,entryArgs,Instruction.step,CPU.advance,CPU.reg,CPU.put]

theorem endpoint_pointers (base : Addr) (s : CPU) :
    Pointers s (entryState .endpoint base (applyArgs endpointArgs s)) := by
  constructor
  all_goals simp (config := {decide := true}) [entryState,applyArgs,endpointArgs,Instruction.step,CPU.advance,CPU.reg,CPU.put]

attribute [local irreducible] applyArgs

theorem entry_keeps (s : CPU) (base : Addr) (pc : s.pc = base + 60) (_event : kind s ≠ 4#64) :
    Pointers s (toEntry base s) := by
  obtain ⟨_,_,_,_,root,tmp,scratch⟩ := dispatch_effect s base pc
  exact Pointers.trans (t := applyArgs selectEvent s) ⟨root,tmp,scratch⟩ (entry_pointers base _)

theorem endpoint_keeps (s : CPU) (base : Addr) (pc : s.pc = base + 60) (_event : kind s = 4#64) :
    Pointers s (toEndpoint base s) := by
  obtain ⟨_,_,_,_,root,tmp,scratch⟩ := dispatch_effect s base pc
  exact Pointers.trans (t := applyArgs selectEvent s) ⟨root,tmp,scratch⟩ (endpoint_pointers base _)

end Discv5.RecordChange.RISCV64
