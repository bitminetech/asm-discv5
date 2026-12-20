import ImportedProofs.Secp256k1Sign.RecordTailEventsX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64 (Grants Observation)
variable {s t u : Cpu} {xs : List RLPHeader.X86_64.Access}
    {ys : List RLPBytes.X86_64.Access} {a : RLPHeader.X86_64.Authority}
    {b : RLPBytes.X86_64.Authority} {g : Grants}

variable {v : Cpu} {events : List Observation}

def storeSites (l : LinkLayout) (s t : Cpu) :=
  (parentTrace (publishArgs ++ [branch .publish l]) s,parentTrace [successOp] t)

theorem zero_events (s : Cpu) : parentTrace [successOp] s = [(s.rip,successOp,[])] := by rfl

theorem Produced.store_point {z trace} (h : Produced a b g l base state work x sk m sig s t u v xs ys events)
    (target : canonical (base + 327) = true) (fit : (wire x sig).length ≤ 300)
    (copy : Transfer g (publishEntry l base (execute recordGuard v)) z (wire x sig) trace) :
    let p := execute recordGuard v
    p.rip = base + 303 ∧ p.regs.rsp = work ∧ p.regs.rbx = state ∧ p.ms = none ∧ z.rip = base + 325 := by
  have cursor : v.regs.rax = v.regs.r12 + BitVec.ofNat 64 (wire x sig).length := by rw [h.dest,h.cursor]
  obtain ⟨_,sp,live,st,_,guard⟩ := final_guard h.candidate h.pc h.copy.transfer.live target cursor
  rcases guard with ⟨big,_⟩ | ⟨_,ip,_⟩
  · omega
  obtain ⟨_,_,_,_,ra⟩ := h.publish_args target fit
  exact ⟨ip,sp.trans h.stack,st.trans h.ptr,live,copy.pc.trans ra⟩

theorem store_sites_public {s' t' : Cpu}
    (pc : s.rip = s'.rip) (sp : s.regs.rsp = s'.regs.rsp) (ptr : s.regs.rbx = s'.regs.rbx)
    (live : s.ms = none) (other : s'.ms = none) (ip : t.rip = t'.rip) :
    storeSites l s t = storeSites l s' t' := by
  rw [storeSites,storeSites,publish_events _ _ live,publish_events _ _ other,
    zero_events,zero_events,pc,sp,ptr,ip]

end Discv5.RecordBuild.X86_64
