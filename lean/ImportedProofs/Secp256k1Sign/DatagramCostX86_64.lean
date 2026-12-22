import ImportedProofs.Secp256k1Sign.DatagramWalk
import ImportedProofs.Secp256k1Sign.DatagramChecksX86_64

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

variable {q : Ticket A l d b i f g s}

def Through.blocks (a : Through q) :=
  beforeCall (familyWord a.t) a.v.regs.rax (flag (checkResult l a.v)) (nextBlock i)

theorem Through.path (a : Through q) :
    a.blocks ++ afterCall (route i).destination = OnDatagram.path (route i) := by
  have front := a.front.copies.fields
  have next := a.decode.fields a.front.rights.next
  exact branch_path front.family next.code next.dest

theorem Through.cost (a : Through q) :
    (a.blocks.flatMap (block l)).length +
      ((afterCall (route i).destination).flatMap (block l)).length ≤ 56 := by
  rw [← List.length_append,← List.flatMap_append,a.path]
  exact path_bound l (route i)

theorem Through.count (a : Through q) :
    a.localEvents.length = (a.blocks.flatMap (block l)).length := by
  simp only [localEvents,entryTrace,frontEvents,dispatchTrace,routeEvents,lastEvents,blocks,beforeCall]
  by_cases family : familyWord a.t = 4#64 <;> by_cases ok : a.v.regs.rax = 0 <;>
    by_cases first : (flag (checkResult l a.v)) = 0 <;>
    simp only [family,ok,first,↓reduceIte,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.length_append,List.length_nil,Crypto.P256.PointLoad.X86_64.parent_trace_length] <;> omega

theorem exit_count (l : LinkLayout) (h : Handler) (t : X86.Cpu) :
    (exitTrace l h t).length = ((afterCall (some h)).flatMap (block l)).length := by
  cases h <;> simp only [exitTrace,tailEvents,afterCall,List.flatMap_cons,List.flatMap_nil,
    List.length_append,List.length_nil,Crypto.P256.PointLoad.X86_64.parent_trace_length] <;> omega

end Discv5.OnDatagram.X86_64
