import ImportedProofs.Secp256k1Sign.DatagramScopeX86_64
import ImportedProofs.Secp256k1Sign.DatagramTwinX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] execute Mem.readSize Mem.writeSize normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : Cpu}
  {xs ys : List Observation} {f g : Grants}


open Crypto.Baseline (Authority)
open Crypto.Poly1305.X86_64 (DataGrants)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.PacketDecode.X86_64 (NativeSchedule NativeEvent)

variable {d : PacketDecode.X86_64.Program} {A : Authority} {v : Cpu}
  {a : Landing d l s.rip (s.regs.rsp-64+8) b i (toDecoder l u)}
  {env : a.entry.call.Environment} {tick : Nat} {events : List NativeEvent}

open Crypto.X86_64 (Event)

variable {q : Ticket A l d b i f g s}

theorem contained_append {es fs} :
    contained s b (es ++ fs) ↔ contained s b es ∧ contained s b fs := by
  simp only [contained,List.mem_append,or_imp,forall_and]
  exact and_and_and_comm

def entryTrace (l : LinkLayout) (s t u : Cpu) :=
  let (a,b,c,d,e,f,g,h) := frontEvents l s t u
  a ++ b ++ c ++ d ++ e ++ f ++ g ++ h

def dispatchTrace (l : LinkLayout) (t : Cpu) :=
  let (a,b,c) := routeEvents l t
  a ++ b ++ c

def exitTrace (l : LinkLayout) (h : Handler) (t : Cpu) :=
  (tailEvents l h t).1 ++ (tailEvents l h t).2

def Through.localEvents (a : Through q) : List Event :=
  entryTrace l s a.t a.u ++ dispatchTrace l a.v ++ lastEvents l i a.v

theorem FrontFields.inside (h : FrontFields s.rip s.regs.rsp b i s t u) (l : LinkLayout) :
    contained s b (entryTrace l s t u) := by
  simp only [entryTrace,frontEvents,contained_append]
  refine ⟨⟨⟨⟨⟨⟨⟨h.enter.inside l rfl,h.first.inside l h.first.top⟩,
    h.test.inside l h.read⟩,?_⟩,h.stage.inside l ⟨h.ctx,h.event⟩⟩,
    h.second.inside l h.second.top⟩,h.decode.inside l h.scratch⟩,h.last.inside l h.last.top⟩
  split
  · rename_i eq
    exact (h.clear eq).inside l h.zero
  · simp [contained]

theorem RouteFields.inside {stack} (h : RouteFields l s.rip stack b i t) :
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

theorem Tail.inside {h} (a : Tail A l s h t) :
    contained s b (exitTrace l h t) := by
  rw [exitTrace,contained_append]
  refine ⟨?_,a.exit_site.inside l a.exit_site.top⟩
  cases h with
  | handshake => simp [tailEvents,contained]
  | message =>
    have site : AtSite s.rip (s.regs.rsp-56) .afterMessage t :=
      ⟨a.pc,a.stack,a.live⟩
    exact site.inside l trivial
  | whoareyou =>
    have site : AtSite s.rip (s.regs.rsp-56) .afterChallenge t :=
      ⟨a.pc,a.stack,a.live⟩
    exact site.inside l trivial

theorem Through.inside (a : Through q) : contained s b a.localEvents := by
  have h := a.front.rights
  have route := a.decode.fields h.next
  rw [localEvents,contained_append,contained_append]
  refine ⟨⟨(a.front.copies.fields).inside l,route.inside⟩,?_⟩
  apply route.last.inside l
  have top : (decideRoute l a.v).regs.rsp = s.regs.rsp-56 := by
    rw [a.decode.selected.stack]
    bv_omega
  unfold nextBlock
  cases reference i <;> exact top

end Discv5.OnDatagram.X86_64
