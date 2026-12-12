import Models.Discv5ShellCloseARM64Windows
import Requirements.Discv5ShellCloseARM64MacOS

namespace Discv5.ShellClose.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (Context Request Completion ResourceState Step Run Authority reference
  PeerMayReplace peerDescriptor)
open Discv5.ShellClose.ARM64.MacOS (patch)
open Discv5.ShellSockaddr.ARM64 (Span Within)

def socketField (s : State) : Region := ⟨(context s).base, 8⟩
def lifecycleField (s : State) : Region := ⟨(context s).base + 16, 8⟩
def allowedWrites (s : State) : List Region := [frame s, socketField s, lifecycleField s]

structure ABI (s v : State) : Prop where
  registers : ∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat < 31 → v.regs.read r = s.regs.read r
  vectors : ∀ r : BitVec 5, 8 ≤ r.toNat → r.toNat < 16 →
    (v.vregs.read r).truncate 64 = (s.vregs.read r).truncate 64
  thread : v.tpidrEl0 = s.tpidrEl0
  symbols : v.symtab = s.symtab

structure SamePublic (targets otherTargets : ImportTargets) (c d : Context)
    (replies otherReplies : Replies) (s u : State) : Prop where
  code : s.pc = u.pc
  stack : s.sp = u.sp
  contextAddress : (context s).base = (context u).base
  returnAddress : continuation s = continuation u
  input : c = d
  imports : targets = otherTargets
  closeResult : replies.close.completion.result = otherReplies.close.completion.result
  cleanupResult : replies.cleanup.completion.result = otherReplies.cleanup.completion.result

def readRegions (s : State) : List Region := frame s :: context s :: importRegions s

def Access (regions : List Region) (permission : Address → Nat → Bool)
    (access : Option (Address × Nat)) : Prop :=
  ∀ ptr width, access = some (ptr, width) →
    (∃ r ∈ regions, Span r.base r.size ptr width) ∧ permission ptr width = true

def Granted (s : State) (targets : ImportTargets) (event : Observation) : Prop :=
  (match event.request with
    | none => (∃ r ∈ codeRegions s, Span r.base r.size event.pc 4) ∧ s.mem.canExec event.pc 4 = true
    | some (.closeSocket _) => event.pc = targets.close ∧ s.mem.canExec event.pc 4 = true
    | some .cleanup => event.pc = targets.cleanup ∧ s.mem.canExec event.pc 4 = true) ∧
  Access (readRegions s) s.mem.canRead event.reads ∧
  Access (allowedWrites s) s.mem.canWrite event.writes

def PeerByte (s : State) (a : Address) : Prop :=
  (∀ r ∈ codeRegions s ++ readRegions s, ¬ r.Contains a) ∧
  (∀ r ∈ allowedWrites s, ¬ r.Contains a) ∧
  ¬ (Region.mk (continuation s) 4).Contains a ∧
  s.mem.canWrite a 1 = true

def requirements : Requirements where
  image := image
  reference := ∀ targets c replies s final trace effects owner socket resources,
    Entry targets c s → Authority c owner socket resources →
    Finished s targets replies trace effects final →
    ∃ result out, Run owner socket (reference c) resources effects result out ∧
      contextEncoded (context s).base final result.context ∧ result.context.Valid ∧
      final.readReg64 .x0 = result.status ∧ result.status = 0
  abi := ∀ targets c replies s final trace effects,
    Entry targets c s → Finished s targets replies trace effects final →
    ABI s final ∧ final.sp = s.sp ∧ final.status = .Running
  memorySafety := ∀ targets c replies s final trace effects,
    Entry targets c s → Finished s targets replies trace effects final →
    (∀ event ∈ trace, Granted s targets event) ∧
    (∀ a, (∀ r ∈ allowedWrites s, ¬Within r.base r.size a) → final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a)
  termination := ∀ targets c replies s, Entry targets c s →
    ∃ trace effects final, Finished s targets replies trace effects final ∧ trace.length ≤ 37 ∧
      ∀ otherTrace otherEffects otherFinal, Finished s targets replies otherTrace otherEffects otherFinal →
        otherTrace = trace ∧ otherEffects = effects ∧ otherFinal = final
  concurrency := (∀ targets c replies s mid final before after leftCalls rightCalls,
    Entry targets c s → Replay s targets replies s before leftCalls mid →
    Replay s targets replies mid after rightCalls final → final.pc = continuation s →
    ∀ a byte, PeerByte s a →
      Replay (patch s a byte) targets replies (patch s a byte) before leftCalls (patch mid a byte) ∧
      Replay (patch s a byte) targets replies (patch mid a byte) after rightCalls (patch final a byte)) ∧
    (∀ owner socket step resources out effects result address value,
      Run owner socket step resources effects result out → PeerMayReplace socket resources address value →
      Run owner socket step (peerDescriptor resources address value) effects result (peerDescriptor out address value))
  publicTrace := ∀ targets otherTargets c d replies other s u t v trace observed effects peerEffects,
    Entry targets c s → Entry otherTargets d u → SamePublic targets otherTargets c d replies other s u →
    Finished s targets replies trace effects t → Finished u otherTargets other observed peerEffects v →
    trace = observed
  disclosure := ∀ targets otherTargets c d replies other s u t v trace observed effects peerEffects,
    Entry targets c s → Entry otherTargets d u → SamePublic targets otherTargets c d replies other s u →
    Finished s targets replies trace effects t → Finished u otherTargets other observed peerEffects v →
    t.readReg64 .x0 = v.readReg64 .x0
  timing := ∀ (cost : Observation → Nat) targets otherTargets c d replies other s u t v trace observed effects peerEffects,
    Entry targets c s → Entry otherTargets d u → SamePublic targets otherTargets c d replies other s u →
    Finished s targets replies trace effects t → Finished u otherTargets other observed peerEffects v →
    (trace.map cost).sum = (observed.map cost).sum
  effects := ∀ targets c replies owner socket resources s final trace effects,
    Entry targets c s → Authority c owner socket resources →
    Finished s targets replies trace effects final →
    trace.filterMap Observation.request = effects.map Prod.fst ∧ effects.length ≤ 2 ∧
    (∃ result out, Run owner socket (reference c) resources effects result out ∧
      (∀ peer, peer ≠ owner → (out.hasReference peer ↔ resources.hasReference peer)) ∧
      (∀ address, (∀ held ∈ socket, address ≠ held.fd) →
        out.descriptors address = resources.descriptors address)) ∧
    final.tpidrEl0 = s.tpidrEl0

end Discv5.ShellClose.ARM64.Windows
