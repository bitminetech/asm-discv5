import Models.Discv5SetEndpointX86_64Public

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline

def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ g s t events, Entry g s → Completed g s t events →
    Result s t ∧ ∀ slot < Discv5.EntrySet.capacity, ∀ off < Discv5.EntrySet.slotSize,
      Discv5.EntrySet.X86_64.slotByte s t.mem slot off =
        (rawUpdate (Discv5.EntrySet.X86_64.oldEntries s)
          (Discv5.EntrySet.X86_64.slotByte s s.mem) (requestedEntries s)).bytes slot off
  abi := ∀ g s t events, Entry g s → Completed g s t events →
    t.rip = continuation s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp+8#64 ∧ keptABI s t ∧
      Discv5.StoreBE.X86_64.keptExtras t = Discv5.StoreBE.X86_64.keptExtras s
  memorySafety := ∀ g s t events, Entry g s → Completed g s t events → AllGranted g s events ∧
    ∀ n mid, NativeRun s.rip (continuation s) s n mid →
      (mid.rip ≠ continuation s → s.regs.rsp.toNat - 160 ≤ mid.regs.rsp.toNat ∧ mid.regs.rsp.toNat ≤ s.regs.rsp.toNat) ∧
      (mid.rip = continuation s → mid.regs.rsp = s.regs.rsp + 8#64)
  termination := ∀ g s, Entry g s → ∃ t n,
    NativeRun s.rip (continuation s) s n t ∧ t.rip = continuation s ∧ t.ms = none ∧ n ≤ 13200 ∧
      ∀ u m, NativeRun s.rip (continuation s) s m u →
        ∃ k, NativeRun s.rip (continuation s) u k t ∧ m+k=n
  concurrency := (∀ g s t u events n, Entry g s → Completed g s t events →
    NativeRun s.rip (continuation s) s n u → ∀ peer byte, PeerOutside s peer → ∃ finish,
      ObservedNativeRun s.rip (continuation s) {u with mem := u.mem.write peer byte}
        ((events.map (fun e => some (eventAccess e))).drop n) finish ∧
      finish = {t with mem := finish.mem} ∧ ∀ a, finish.mem.read a = (t.mem.write peer byte).read a) ∧
    (∀ g h s u t v left right, Separate s u → Entry g s → Entry h u →
      Completed g s t left → Completed h u v right →
      ∀ e ∈ left, ∀ f ∈ right, ∀ a, ¬(Writes e a ∧ Touches f a) ∧ ¬(Writes f a ∧ Touches e a))
  publicTrace := ∀ g h s u t v events other, Entry g s → Entry h u → SamePublic s u →
    Completed g s t events → Completed h u v other → events = other
  disclosure := ∀ g h s u t v events other, Entry g s → Entry h u → SamePublic s u →
    Completed g s t events → Completed h u v other → events = other ∧ t.regs.rax = v.regs.rax ∧
      PostFrame s t.mem ∧ PostFrame u v.mem
  timing := ∀ charge g h s u t v events other, Entry g s → Entry h u → SamePublic s u →
    Completed g s t events → Completed h u v other → publicCost charge events = publicCost charge other
  effects := ∀ g s t events, Entry g s → Completed g s t events →
    Discv5.StoreBE.X86_64.keptExtras t = Discv5.StoreBE.X86_64.keptExtras s

end Discv5.SetEndpoint.X86_64
