import ImportedProofs.Discv5ENRDecode.X86Frame

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

def capacity (s : Cpu) := s.mem.readSize .q (s.regs.get .rbp)

/-- The scratch check is unsigned. The fail branch returns directly via
    the common epilogue, before clearing or otherwise writing the output. -/
def guardState (s : Cpu) : Cpu :=
  {s with
    flags := Flags.sub .q (capacity s) 10240#64 s.flags
    rip := if (capacity s).toNat < 10240 then s.rip + 1135#64 else s.rip + 14#64}

theorem guard_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 1135#64) = true) :
    execute Block.at28.ops s = guardState s := by
  simp only [Block.ops, execute, List.foldl_cons, List.foldl_nil]
  rw [step_cmp_mem_imm .q _ _ live rfl]
  have addr : ({base := some .rbp} : Ea).addr s (s.rip + 8#64) = s.regs.get .rbp := by
    simp [Ea.addr, Ea.offset]
  rw [step_jcc _ _ (by exact live) (by
    intro _
    change canonical (s.rip + 8#64 + 6#64 + 1121#64) = true
    rw [BitVec.add_assoc, BitVec.add_assoc]
    exact target)]
  change ({s with
    flags := Flags.sub .q (s.mem.readSize .q (({base := some .rbp} : Ea).addr s (s.rip + 8#64))) 10240#64 s.flags
    rip := if Flags.subCF .q (s.mem.readSize .q (({base := some .rbp} : Ea).addr s (s.rip + 8#64))) 10240#64
        then s.rip + 8#64 + 6#64 + 1121#64 else s.rip + 8#64 + 6#64} : Cpu) = _
  rw [addr, BitVec.add_assoc, BitVec.add_assoc]
  simp only [BitVec.add_assoc, guardState, capacity, Flags.subCF, Value.uval, Value.trunc_q, decide_eq_true_eq]
  rfl

theorem guard_grants {s : Cpu} {a : Authority}
    (read : DataPermitted a ⟨false, s.regs.get .rbp, 8⟩) : DataGrants a Block.at28.ops s := by
  refine ⟨⟨[⟨false, s.regs.get .rbp, 8⟩], ?_, ?_⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · change some [(⟨false, ({base := some .rbp} : Ea).addr s (s.rip + 8#64), 8⟩ : Crypto.ARM64.Imported.DataAccess)] = _
    simp [Ea.addr, Ea.offset]
  · simpa using read

theorem guard_replay {base : Val} {layout : LinkLayout} {s : Cpu} {a : Authority}
    (pc : s.rip = base + 28#64) (live : s.ms = none)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base a)
    (read : DataPermitted a ⟨false, s.regs.get .rbp, 8⟩) :
    LinkedReplay (family base layout) a s (parentTrace Block.at28.ops s) (guardState s) := by
  have target : canonical (s.rip + 1135#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact (code.code 1163 (by rw [size_eq]; decide)).1
  rw [← guard_effect s live target]
  exact Block.replay .at28 pc image code (guard_grants read) (by rw [guard_effect s live target]; exact live)

end Discv5.ENRDecode.X86_64
