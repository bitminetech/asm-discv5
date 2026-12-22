import ImportedProofs.Secp256k1Sign.DatagramScopeARM64
import ImportedProofs.Secp256k1Sign.DatagramTwinARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Completed Entry)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.PacketDecode.ARM64 (stackBuffer)
open Crypto.Baseline (Region)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] runDecoded Memory.read8 Memory.read64 dispatch normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : State}
  {xs ys : List Copy.ARM64.Observation}


variable {d : Decoder} {v : State}
  {a : Landing d l s.pc (s.sp-96) b i (toDecoder l u)}
  {env : a.entry.call.Environment} {tick : Nat} {events : List InstructionObservation}


variable {q : Ticket l d b i s}

theorem contained_append {es fs} :
    contained s b (es ++ fs) ↔ contained s b es ∧ contained s b fs := by
  simp only [contained,List.mem_append,or_imp,forall_and]
  exact and_and_and_comm

def entryTrace (l : LinkLayout) (s t u : State) :=
  let (a,b,c,d,e,f,g,h) := frontEvents l s t u
  a ++ b ++ c ++ d ++ e ++ f ++ g ++ h

def dispatchTrace (l : LinkLayout) (t : State) :=
  let (a,b,c) := routeEvents l t
  a ++ b ++ c

def exitTrace (l : LinkLayout) (h : Handler) (t : State) :=
  (tailEvents l h t).1 ++ (tailEvents l h t).2

def Through.localEvents (a : Through q) : List InstructionObservation :=
  entryTrace l s a.t a.u ++ dispatchTrace l a.v ++ lastEvents l i a.v

theorem FrontFields.inside (h : FrontFields s.pc s.sp b i s t u) (l : LinkLayout) :
    contained s b (entryTrace l s t u) := by
  simp only [entryTrace,frontEvents,contained_append]
  refine ⟨⟨⟨⟨⟨⟨⟨h.enter.inside l rfl,h.first.inside l trivial⟩,
    h.test.inside l h.read⟩,?_⟩,h.stage.inside l ⟨h.ctx,h.event⟩⟩,
    h.second.inside l trivial⟩,h.decode.inside l h.scratch⟩,h.last.inside l trivial⟩
  split
  · rename_i eq
    exact (h.clear eq).inside l h.zero
  · simp [contained]

theorem RouteFields.inside {stack} (h : RouteFields l s.pc stack b i t) :
    contained s b (dispatchTrace l t) := by
  simp only [dispatchTrace,routeEvents,contained_append]
  refine ⟨⟨h.test.inside l trivial,?_⟩,?_⟩
  · split
    · rename_i ok
      exact (h.reset ok).inside l (h.ctx ok)
    · simp [contained]
  · split
    · rename_i ok
      split
      · simp [contained]
      · rename_i miss
        exact (h.second ok miss).inside l trivial
    · simp [contained]

theorem Tail.inside {h} (a : Tail l s h t) :
    contained s b (exitTrace l h t) := by
  rw [exitTrace,contained_append]
  refine ⟨?_,a.exit_site.inside l a.exit_site.top⟩
  cases h with
  | handshake => simp [tailEvents,contained]
  | message =>
    have site : AtSite s.pc (s.sp-96) .afterMessage t :=
      ⟨a.pc,a.stack,a.live,trivial⟩
    exact site.inside l trivial
  | whoareyou =>
    have site : AtSite s.pc (s.sp-96) .afterChallenge t :=
      ⟨a.pc,a.stack,a.live,trivial⟩
    exact site.inside l trivial

theorem Through.inside (a : Through q) : contained s b a.localEvents := by
  have h := a.front.rights
  have route := a.decode.fields h.next
  rw [localEvents,contained_append,contained_append]
  refine ⟨⟨(a.front.copies.fields h.live h.read).inside l,route.inside⟩,?_⟩
  unfold lastEvents nextBlock
  cases sel : reference i with
  | none =>
    have pass := a.decode.selected
    have pc := pass.pc
    rw [nextBlock,sel] at pc
    have site : AtSite s.pc (s.sp-96) .exit (decideRoute l a.v) :=
      ⟨pc,pass.stack,pass.live,(h.exit_read a.front.copies a.decode sel).access⟩
    exact site.inside l site.top
  | some d => exact (route.last d sel).inside l trivial

end Discv5.OnDatagram.ARM64
