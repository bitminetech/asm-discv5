import Proofs.Discv5SessionPutARM64PolicyEqual
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

/-- A memory-interfered peer satisfying the same entry and public-field
conditions executes the same fetched trace and retains its own memory away
from the caller frame, lookup frame and selected 112-byte destination. -/
theorem entry_policy_peer_replay {base stop : Address} {s : State} {other : Memory}
    (original : EntryPolicy base stop s)
    (peer : EntryPolicy base stop {s with mem := other})
    (same : EntryPublicEq base s {s with mem := other}) :
    ∃ trace t u, Replay base stop s trace t ∧ Replay base stop {s with mem := other} trace u ∧
      t.pc = stop ∧ u.pc = stop ∧ t.readReg64 .x0 = u.readReg64 .x0 ∧
      (∀ x, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 x →
        ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains x →
        ¬Discv5.Zero.ARM64.Within (selectedAtEntry s) 112 x → t.mem.cells x = s.mem.cells x) ∧
      (∀ x, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack {s with mem := other}).base 96 x →
        ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base {s with mem := other})).Contains x →
        ¬Discv5.Zero.ARM64.Within (selectedAtEntry {s with mem := other}) 112 x → u.mem.cells x = other.cells x) := by
  obtain ⟨trace,t,u,run,peerRun,facts,peerFacts,atStop,peerStop,ret,_⟩ := entry_policy_equal original peer same
  obtain ⟨_,_,_,_,_,_,_,frame,_,_⟩ := facts
  obtain ⟨_,_,_,_,_,_,_,peerFrame,_,_⟩ := peerFacts
  exact ⟨trace,t,u,run,peerRun,atStop,peerStop,ret,frame,peerFrame⟩
end Discv5.SessionPut.ARM64
