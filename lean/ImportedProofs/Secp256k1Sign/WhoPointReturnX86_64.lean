import ImportedProofs.Secp256k1Sign.WhoPointEntryX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read Event Environment)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.SendMessage (Within)
open Discv5.Init.X86_64.KeyCall (Entry CallResources Return budget)

set_option maxHeartbeats 2900000
set_option maxRecDepth 39000
attribute [local irreducible] keyContext publicKey ephemeral invokeSite

variable {s t u v x y : Cpu} {l : LinkLayout} {i k : Input} {j : Nat}
  {sha : Val} {d : UInt32} {g f auth owner : Authority} {a b : BorrowScope} {tr xs : List Event}

open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (fromReg)

def pointEvents (l : LinkLayout) (x y : Cpu) :=
  invokeEvents l .publicKey x ++ [parentTrace (block l (.test .key)) y]

def pointView (l : LinkLayout) (s : Cpu) : List (List Event) :=
  [[(s.rip + 82,⟨.lea .q .rdi (fromReg .r15 13096),7⟩,[]),
    (s.rip + 82 + 7,⟨.lea .q .rsi (fromReg .r15 13128),7⟩,[])],
   [(s.rip + 82 + 14,callInstruction l .publicKey,[⟨true,s.regs.rsp - 56 - 8,8⟩])],
   [(s.rip + 101,checkStatus,[]),(s.rip + 101 + 3,⟨.jcc .ne 483,6⟩,[])]]

theorem ScalarStart.events {env tick} (h : ScalarStart a auth l s i j sha d g u)
    (run : Sampled a auth l s i j sha d g env tick u x y xs tr) :
    pointEvents l x y = pointView l s := by
  obtain ⟨draw,point,⟨_,_,key⟩,_⟩ := run
  obtain ⟨after,ip⟩ := h.site.after draw.2.2.2
  have stack : (execute publicArgs x).regs.rsp = x.regs.rsp := (public_key x after.live).2.2.2.2.1
  have ret := key.post.continuation.trans point.back
  rw [pointEvents,invokeEvents,point_events _ _ after.live,public_decoded,call_events,
    (public_key x after.live).1,stack,ip,after.stack,key_events _ _ key.post.live,ret]
  rfl

theorem pointView.same (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) :
    pointView l s = pointView l t := by
  unfold pointView
  rw [pc,sp]

end Discv5.OnWhoareyou.X86_64
