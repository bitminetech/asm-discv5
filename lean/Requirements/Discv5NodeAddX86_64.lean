import Models.Discv5NodeAddX86_64Contract

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd

def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ g s t enr events, Entry g s enr → Completed s t events →
    t.regs.rax = decisionPointer s (reference (view s) (decodedRecord s enr)) ∧
    (∀ i marker bucket ep, reference (view s) (decodedRecord s enr) = .install i marker bucket ep →
      t.regs.rax = slotAddress (view s) i ∧
      (∀ j < 448, t.mem.read (slotAddress (view s) i + BitVec.ofNat 64 j) =
        installedByte s enr (endpointByte ep) marker bucket j) ∧
      t.mem.readSize .q (stateBase s+168#64) = (if nextRefresh s = 0#64 then now s + 1000#64 else nextRefresh s)) ∧
    (∀ i ep, reference (view s) (decodedRecord s enr) = .refresh i ep →
      t.regs.rax = slotAddress (view s) i ∧
      (∀ j < 448, t.mem.read (slotAddress (view s) i + BitVec.ofNat 64 j) =
        refreshedByte s enr ep (slotAddress (view s) i) j) ∧
      t.mem.readSize .q (stateBase s+168#64) = nextRefresh s) ∧
    ((reference (view s) (decodedRecord s enr) = .omit ∨
      ∃ i, reference (view s) (decodedRecord s enr) = .retain i) →
      ∀ p, ¬(stack s).Contains p → t.mem.read p = s.mem.read p) ∧
    (∀ p, ¬(stack s).Contains p → ¬(⟨t.regs.rax,448⟩ : Region).Contains p →
      ¬(refreshLoan s).Contains p → t.mem.read p = s.mem.read p)
  abi := ∀ g s t enr events, Entry g s enr → Completed s t events →
    t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
    Nonvolatile s t ∧ platformState t = platformState s ∧ t.ms = none
  memorySafety := ∀ g s u enr pre, Entry g s enr → Replay s.rip (continuation s) s pre u →
    prefixStackSafe s u ∧ AllByteGranted g s pre ∧
    (∀ p, (∀ r ∈ writeRegions s, ¬r.Contains p) → u.mem.read p = s.mem.read p) ∧
    (u.rip ≠ continuation s → ∃ i, linkedFetch s.rip u = some i ∧
      platformSupported i = true ∧ ByteGranted g s (observe u i))
  termination := ∀ g s enr, Entry g s enr → ∃ t events, Completed s t events ∧ events.length ≤ 256970 ∧
    ∀ u pre, Replay s.rip (continuation s) s pre u →
      ∃ post, events = pre ++ post ∧ Replay s.rip (continuation s) u post t ∧ pre.length + post.length ≤ 256970
  concurrency := ∀ g s t u enr pre post, Entry g s enr →
    Replay s.rip (continuation s) s pre u → Replay s.rip (continuation s) u post t →
    ∀ a b, PeerOutside s a → ∃ patched, Replay s.rip (continuation s) {u with mem := u.mem.write a b} post patched ∧
      BytePatch t patched a b
  publicTrace := ∀ ga gb a b left right ua ub ea eb, Entry ga a left → Entry gb b right →
    PublicEq a b left right → Replay a.rip (continuation a) a ea ua → Replay b.rip (continuation b) b eb ub →
    ea.length = eb.length → ea = eb
  disclosure := ∀ ga gb a b left right ta tb ea eb, Entry ga a left → Entry gb b right →
    PublicEq a b left right → Completed a ta ea → Completed b tb eb → ta.regs.rax = tb.regs.rax
  timing := ∀ charge ga gb a b left right ta tb ea eb, Entry ga a left → Entry gb b right →
    PublicEq a b left right → Completed a ta ea → Completed b tb eb → time charge ea = time charge eb
  effects := ∀ i ∈ (instructions ++ Discv5.ENREndpoint.X86_64.instructions ++
    Discv5.Model.ByteEqual.X86_64.instructions ++ Discv5.NodeFind.X86_64.instructions ++
    Discv5.IPFits.X86_64.instructions ++ Discv5.IPLAN.X86_64.instructions ++
    Discv5.Model.PrefixEqual.X86_64.instructions ++ Discv5.Bucket.X86_64.instructions ++
    Discv5.LogDistance.X86_64.instructions ++ Discv5.Model.NodeCount.X86_64.instructions ++
    Discv5.Zero.X86_64.instructions ++ Discv5.Copy.X86_64.instructions), platformSupported i = true

end Discv5.NodeAdd.X86_64
