import Models.Discv5SetEndpointARM64Boundary

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline

def requirements : Requirements where
  image := arm64Image words
  reference := ∀ s t events, Entry s → Completed s t events →
    Result s t ∧ ∀ slot < Discv5.EntrySet.capacity, ∀ off < Discv5.EntrySet.slotSize,
      Discv5.EntrySet.ARM64.oldByte s t.mem slot off =
        (rawUpdate (Discv5.EntrySet.ARM64.oldEntries s)
          (Discv5.EntrySet.ARM64.oldByte s s.mem) (requestedEntries s)).bytes slot off
  abi := ∀ s t events, Entry s → Completed s t events →
    t.status = .Running ∧ t.pc = continuation s ∧ t.sp = s.sp ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      ∀ n u, RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u →
        u.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  memorySafety := ∀ s t events, Entry s → Completed s t events →
    AllDirect s events ∧ AllNested s events ∧ ∀ a, t.mem.perm a = s.mem.perm a
  termination := ∀ s, Entry s → ∃ t events, Completed s t events ∧ events.length ≤ 13200 ∧
    RetiresUntil (program s.pc) (fun st => st.pc = continuation s) events.length s t ∧
    ∀ n u, RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u →
      ∃ remaining, n + remaining ≤ 13200 ∧
        RetiresUntil (program s.pc) (fun st => st.pc = continuation s) remaining u t
  concurrency := (∀ s t u events n, Entry s → Completed s t events →
    RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u →
    ∀ peer byte, (∀ r ∈ loans s, ¬r.Contains peer) →
      AccessRetires s.pc (continuation s) (patch u peer byte)
        ((events.map eventAccess).drop n) (patch t peer byte)) ∧
    (∀ s u t v left right, Separate s u → Entry s → Entry u →
      Completed s t left → Completed u v right →
      ∀ e ∈ left, ∀ f ∈ right, ∀ a, ¬ (Writes e a ∧ Touches f a) ∧ ¬ (Writes f a ∧ Touches e a))
  publicTrace := ∀ s u t v events other, Entry s → Entry u → SamePublic s u →
    Completed s t events → Completed u v other → events = other
  disclosure := ∀ s u t v events other, Entry s → Entry u → SamePublic s u →
    Completed s t events → Completed u v other →
    events = other ∧ t.readReg64 .x0 = v.readReg64 .x0 ∧
      (∀ a, ¬ (stack s).Contains a → ¬ (table s).Contains a → t.mem.cells a = s.mem.cells a) ∧
      (∀ a, ¬ (stack u).Contains a → ¬ (table u).Contains a → v.mem.cells a = u.mem.cells a)
  timing := ∀ charge s u t v events other, Entry s → Entry u → SamePublic s u →
    Completed s t events → Completed u v other → publicCost charge events = publicCost charge other
  effects := ∀ s t events, Entry s → Completed s t events →
    (t.vregs, t.tpidrEl0, t.fpsr, t.brk, t.fs, t.oracleIdx, t.exclFails, t.trace) =
      (s.vregs, s.tpidrEl0, s.fpsr, s.brk, s.fs, s.oracleIdx, s.exclFails, s.trace)

end Discv5.SetEndpoint.ARM64
