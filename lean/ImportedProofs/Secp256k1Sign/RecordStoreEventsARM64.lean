import ImportedProofs.Secp256k1Sign.RecordTailEventsARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Observation)
variable {s t u : State} {xs : List RLPHeader.ARM64.Access}
    {ys : List RLPBytes.ARM64.Access} {events : List Observation}

variable {v : State}

def storeSites (l : LinkLayout) (s t : State) :=
  (decodedEvents (publishArgs ++ [branch l .publish]) s,
   decodedEvents [.moveWide .W64 .MOVZ .x0 0 0] t)

theorem zero_events (s : State) :
    decodedEvents [.moveWide .W64 .MOVZ .x0 0 0] s =
      [observation s.pc (s.pc + 4) s.sp s.sp] := by rfl

theorem Produced.store_point {z trace} (h : Produced l base state work x sk m sig s t u v xs ys events)
    (write : v.mem.canWrite (state + 184) 8 = true) (fit : (wire x sig).length ≤ 300)
    (copy : Transfer (publishEntry l v) z (wire x sig) trace) :
    let p := runDecoded recordGuard v
    p.pc = base + 0x10c ∧ p.sp = work ∧ p.readReg64 .x19 = state ∧
      p.mem.canWrite (p.readReg64 .x19 + 184) 8 = true ∧ z.pc = base + 0x11c ∧ z.sp = work := by
  obtain ⟨mem,sp,_,st,guard⟩ := final_guard h.candidate h.pc h.stack h.cursor
  rcases guard with ⟨big,_⟩ | ⟨_,ip,_⟩
  · omega
  obtain ⟨_,ra,top,_⟩ := h.publish_args write fit
  exact ⟨ip,sp,st.trans h.ptr,by rw [mem,st,h.ptr,write],copy.pc.trans ra,copy.stack.trans top⟩

theorem store_sites_public {s' t' : State}
    (pc : s.pc = base + 0x10c) (pc' : s'.pc = base + 0x10c)
    (write : s.mem.canWrite (s.readReg64 .x19 + 184) 8 = true)
    (other : s'.mem.canWrite (s'.readReg64 .x19 + 184) 8 = true)
    (sp : s.sp = s'.sp) (ptr : s.readReg64 .x19 = s'.readReg64 .x19)
    (ip : t.pc = t'.pc) (top : t.sp = t'.sp) :
    storeSites l s t = storeSites l s' t' := by
  rw [storeSites,storeSites,publish_events l pc write,publish_events l pc' other,
    zero_events,zero_events,pc,pc',sp,ptr,ip,top]

end Discv5.RecordBuild.ARM64
