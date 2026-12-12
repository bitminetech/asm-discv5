import Models.Discv5ShellCloseX86_64Windows
import Requirements.Discv5ShellCloseX86_64Linux

namespace Discv5.ShellClose.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (Context Request Completion ResourceState Run Authority reference
  PeerMayReplace peerDescriptor)
open Discv5.ShellClose.X86_64.Linux (patchMemory)

def socketField (s : Cpu) : Region := ⟨(context s).base, 8⟩
def lifecycleField (s : Cpu) : Region := ⟨(context s).base + 16, 8⟩
def allowedWrites (s : Cpu) : List Region := [frame s, socketField s, lifecycleField s]

def Ambient (s u : Cpu) : Prop :=
  u.fsBase = s.fsBase ∧ u.gsBase = s.gsBase ∧ u.flags.df = s.flags.df ∧
    u.mxcsr &&& 0xffffffc0#32 = s.mxcsr &&& 0xffffffc0#32

def calleeRegisters : List GPR := [.rbx, .rbp, .r12, .r13, .r14, .r15]

structure SamePublic (targets otherTargets : ImportTargets) (c d : Context)
    (replies otherReplies : Replies) (s u : Cpu) : Prop where
  code : s.rip = u.rip
  stack : s.regs.rsp = u.regs.rsp
  contextAddress : (context s).base = (context u).base
  returnAddress : continuation s = continuation u
  input : c = d
  imports : targets = otherTargets
  closeResult : replies.close.completion.result = otherReplies.close.completion.result
  cleanupResult : replies.cleanup.completion.result = otherReplies.cleanup.completion.result

  closeHome : replies.close.homeWrites.map Prod.fst = otherReplies.close.homeWrites.map Prod.fst
  cleanupHome : replies.cleanup.homeWrites.map Prod.fst = otherReplies.cleanup.homeWrites.map Prod.fst

def readRegions (s : Cpu) : List Region := importRegions s ++ [frame s, context s, returnSlot s]

def Access (regions : List Region) (grant : Val → Prop) (span : Option (Val × Nat)) : Prop :=
  ∀ a width, span = some (a, width) → ∃ r ∈ regions, ∀ i < width,
    let p := a + BitVec.ofNat 64 i
    r.Contains p ∧ canonical p = true ∧ grant p

def Granted (g : Grants) (s : Cpu) (targets : ImportTargets) (event : Observation) : Prop :=
  (match event.request with
    | none => ∃ r ∈ codeRegions s, ∀ i < event.width,
        let p := event.pc + BitVec.ofNat 64 i
        r.Contains p ∧ canonical p = true ∧ g.executable p
    | some (.closeSocket _) => event.pc = targets.close ∧ canonical event.pc = true ∧ g.executable event.pc
    | some .cleanup => event.pc = targets.cleanup ∧ canonical event.pc = true ∧ g.executable event.pc) ∧
  Access (readRegions s) g.readable event.reads ∧
  Access (allowedWrites s) g.writable event.writes ∧
  (∀ addr ∈ event.home, (frame s).Contains addr ∧ canonical addr = true ∧ g.writable addr)

def PeerByte (g : Grants) (s : Cpu) (a : Val) : Prop :=
  (∀ r ∈ codeRegions s ++ readRegions s, ¬ r.Contains a) ∧
  (∀ r ∈ allowedWrites s, ¬ r.Contains a) ∧ a ≠ continuation s ∧ g.writable a

def patch (s : Cpu) (a : Val) (byte : BitVec 8) : Cpu :=
  {s with mem := patchMemory s.mem a byte}

def requirements : Requirements where
  image := image
  reference := ∀ g targets c replies s final trace effects owner socket resources,
    Entry g targets c s → Authority c owner socket resources →
    Finished s targets replies trace effects final →
    ∃ result out, Run owner socket (reference c) resources effects result out ∧
      contextEncoded (context s).base final result.context ∧ result.context.Valid ∧
      final.regs.rax = result.status ∧ result.status = 0
  abi := ∀ g targets c replies s final trace effects,
    Entry g targets c s → Finished s targets replies trace effects final →
    (∀ r ∈ calleeRegisters, final.regs.get r = s.regs.get r) ∧
    Ambient s final ∧ final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none
  memorySafety := ∀ g targets c replies s final trace effects,
    Entry g targets c s → Finished s targets replies trace effects final →
    (∀ event ∈ trace, Granted g s targets event) ∧
    (∀ a, (∀ r ∈ allowedWrites s, ¬r.Contains a) → final.mem.read a = s.mem.read a)
  termination := ∀ g targets c replies s, Entry g targets c s →
    ∃ trace effects final, Finished s targets replies trace effects final ∧ trace.length ≤ 37 ∧
      ∀ otherTrace otherEffects otherFinal, Finished s targets replies otherTrace otherEffects otherFinal →
        otherTrace = trace ∧ otherEffects = effects ∧ otherFinal = final
  concurrency := (∀ g targets c replies s mid final before after leftCalls rightCalls,
    Entry g targets c s → Replay s targets replies s before leftCalls mid →
    Replay s targets replies mid after rightCalls final → final.rip = continuation s →
    ∀ a byte, PeerByte g s a →
      Replay (patch s a byte) targets replies (patch s a byte) before leftCalls (patch mid a byte) ∧
      Replay (patch s a byte) targets replies (patch mid a byte) after rightCalls (patch final a byte)) ∧
    (∀ owner socket step resources out effects result address value,
      Run owner socket step resources effects result out → PeerMayReplace socket resources address value →
      Run owner socket step (peerDescriptor resources address value) effects result (peerDescriptor out address value))
  publicTrace := ∀ g otherGrants targets otherTargets c d replies other s u t v trace observed effects peerEffects,
    Entry g targets c s → Entry otherGrants otherTargets d u → SamePublic targets otherTargets c d replies other s u →
    Finished s targets replies trace effects t → Finished u otherTargets other observed peerEffects v →
    trace = observed
  disclosure := ∀ g otherGrants targets otherTargets c d replies other s u t v trace observed effects peerEffects,
    Entry g targets c s → Entry otherGrants otherTargets d u → SamePublic targets otherTargets c d replies other s u →
    Finished s targets replies trace effects t → Finished u otherTargets other observed peerEffects v →
    t.regs.rax = v.regs.rax
  timing := ∀ (cost : Observation → Nat) g otherGrants targets otherTargets c d replies other s u t v trace observed effects peerEffects,
    Entry g targets c s → Entry otherGrants otherTargets d u → SamePublic targets otherTargets c d replies other s u →
    Finished s targets replies trace effects t → Finished u otherTargets other observed peerEffects v →
    (trace.map cost).sum = (observed.map cost).sum
  effects := ∀ g targets c replies owner socket resources s final trace effects,
    Entry g targets c s → Authority c owner socket resources →
    Finished s targets replies trace effects final →
    trace.filterMap Observation.request = effects.map Prod.fst ∧ effects.length ≤ 2 ∧
    (∃ result out, Run owner socket (reference c) resources effects result out ∧
      (∀ peer, peer ≠ owner → (out.hasReference peer ↔ resources.hasReference peer)) ∧
      (∀ address, (∀ held ∈ socket, address ≠ held.fd) →
        out.descriptors address = resources.descriptors address)) ∧
    final.fsBase = s.fsBase ∧ final.gsBase = s.gsBase

end Discv5.ShellClose.X86_64.Windows
