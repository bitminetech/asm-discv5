import ImportedProofs.Discv5OnHandshake.RISCV64RecordHashTrace

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.Reference (ByteList)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length peerWindow_append)

set_option maxRecDepth 38000
set_option maxHeartbeats 3600000

variable {s t u v : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start mid out : RegisterMachine}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat}
  {groups : List (List Access)} {i n : Nat} {stop base : Addr} {es : List Access}
  {peers : List (Option (PeerWrite layout ram))}

open Discv5.IDVerify.RISCV64 (hashCallView hashLayout hashPeer hashCallView_message)
open Discv5.Hash.RISCV64 (HashNativeRun)

theorem HashCall.Checked.retired
    (proof : HashCall.Checked (HashCall.binding linked) u env tick m es out)
    (idle : ∀ k, env k = none) (outside : ¬layout.observed stop)
    (safe : Covered (· ≠ stop) es) :
    Retired stop m (HashCall.cost (HashCall.binding linked) u) out := by
  obtain ⟨path,⟨p,entry⟩,chosen⟩ := proof
  have h (k : Nat) : (env k).map (hashPeer u) = none := by rw [idle]; rfl
  have len : HashCall.cost (HashCall.binding linked) (hashCallView layout u u) =
      HashCall.cost (HashCall.binding linked) u := by
    unfold HashCall.cost HashCall.digestSteps
    rw [hashCallView_message]
    rfl
  rw [← len]
  refine HashNativeRun.keccak_retired entry path chosen outside safe ?_ ?_ ?_ ?_
  · exact ⟨Quiet.window h,h _,Quiet.window h,Quiet.window h,h _,h _⟩
  · intro k; exact h _
  · exact Quiet.window h
  · exact h _

variable {x y : Lane linked input size} {tr : Trace}

theorem Witness.retired (w : Witness x tick m tr out)
    (idle : ∀ k, x.env k = none) (outside : ¬x.layout.observed stop) :
    Retired stop m tr.steps out := by
  have within : ∀ a, x.layout.observed a → a ≠ stop := by rintro _ h rfl; exact outside h
  induction w with
  | plain path noHash => exact path.retired_plain idle (path.inside within) noHash
  | hash call safe => exact call.retired idle outside (widen within safe)
  | join _ _ l r => exact l.append r

theorem Entry.physical (entry : Entry x) (idle : ∀ k, x.env k = none) :
    ∃ tr out v, x.Scheduled 0 tr out v ∧ Finished x out v ∧
      Retired (x.s.reg 1) x.start tr.steps out ∧ tr.steps ≤ decoderBound linked := by
  obtain ⟨tr,bound,⟨out,v,path,done⟩,_⟩ := Both.certified entry.toLoader entry.toLoader rfl 0 0
  exact ⟨tr,out,v,done.scheduled entry path.erase,done,path.retired idle entry.continuation,bound⟩

theorem Entry.common_report (a : Entry x) (b : Entry y)
    (same : x.s.regs = y.s.regs) (idle : ∀ k, x.env k = none) (other : ∀ k, y.env k = none)
    (one : Retired (x.s.reg 1) x.start n m) (two : Retired (y.s.reg 1) y.start i out)
    (first : m.regs.get? .PC = some (x.s.reg 1)) (last : out.regs.get? .PC = some (y.s.reg 1)) :
    ∃ log : Trace, ∃ z w, n = log.steps ∧ i = log.steps ∧ log.steps ≤ decoderBound linked ∧
      x.Scheduled 0 log m z ∧ Finished x m z ∧ y.Scheduled 0 log out w ∧ Finished y out w := by
  obtain ⟨log,cost,⟨l,z,p,f⟩,⟨r,w,q,g⟩⟩ := Both.certified a.toLoader b.toLoader same 0 0
  have left := f.scheduled a p.erase
  have right := g.scheduled b q.erase
  obtain ⟨k,rfl⟩ := one.unique (p.retired idle a.continuation) first left.2.2.1
  obtain ⟨j,rfl⟩ := two.unique (q.retired other b.continuation) last right.2.2.1
  exact ⟨log,z,w,k,j,cost,left,f,right,g⟩

end Discv5.ENRDecode.RISCV64
