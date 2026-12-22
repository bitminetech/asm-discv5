import ImportedProofs.Secp256k1Sign.WhoAtScanARM64
import ImportedProofs.Secp256k1Sign.WhoScanInput

namespace Discv5.OnWhoareyou.ARM64

open Discv5.Baseline
open Discv5.RequestsResend (Releases)
open Discv5.RequestsResend.ARM64
open RequestDispatch (record)
open Arm64

set_option maxRecDepth 44000
set_option maxHeartbeats 3200000

open EthLibIdentity.Networking.Discv5 (SessionKeys)
open RequestsResend (Counts)


open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {i r : Input} {j : Fin 32} {l : LinkLayout} {code : Address → Prop}
    {s t u v x y : State} {key key' : SessionKeys} {out out' : PacketEncode.Output}

structure ScanReturn (s : State) (i : Input) : Prop where
  arch : i.layout.isa = .arm64
  top : i.layout.childSP = s.sp - 96
  aligned : (s.sp - 96) &&& 15 = 0

theorem ScanReturn.loan (h : ScanReturn s i) (code : Address → Prop) :
    ∀ b < 96, scanLoan i.layout code (s.sp - 96 + BitVec.ofNat 64 b) := by
  intro b hb
  have owns : i.layout.own = 96 := by rw [SendMessage.Layout.own,h.arch]
  have link : i.layout.linkBytes = 0 := by rw [SendMessage.Layout.linkBytes,h.arch];rfl
  refine .inr ⟨b,by omega,by omega,?_⟩
  rw [h.top]

attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference PacketEncode.reference

theorem AtScan.pair (a : AtScan l s i j key out u x)
    (b : AtScan l t r j key' out' v y)
    (c : Driver (forResend i).layout (forwarded i key out) j (scanLoan i.layout code) x)
    (d : Driver (forResend i).layout (forwarded r key' out') j (scanLoan i.layout code) y)
    (left : Boundary c) (right : Boundary d)
    (f : ScanInput i j key out code) (g : ScanInput r j key' out' code)
    (pub : ResendPublic (forResend i) (forResend r) j (forwarded i key out) (forwarded r key' out'))
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (lr : s.readReg64 .lr = t.readReg64 .lr)
    (bind : ∀ j, (c j).bind = (d j).bind)
    (layout : i.layout = r.layout) (one : ScanReturn s i) (two : ScanReturn t r)
    (read : ∀ es z, Execution c es z →
      ∀ i : Fin 12, z.mem.canRead (z.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (read' : ∀ es z, Execution d es z →
      ∀ i : Fin 12, z.mem.canRead (z.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ∃ es p q, Execution c es p ∧ Execution d es q ∧ es.length ≤ 354 ∧
      Settlement c es p ∧ Settlement d es q ∧
      Sent l s i (scanLoan i.layout code) p ∧ Sent l t r (scanLoan i.layout code) q ∧
      decodedEvents (block l .exit) p = decodedEvents (block l .exit) q ∧
      Releases (forResend i).layout (scanLoan i.layout code)
        (RequestsResend.reference i.mem (forResend i).layout (forwarded i key out) (request i j.val))
        (RequestsResend.reference r.mem (forResend r).layout (forwarded r key' out') (request r j.val))
        x.mem y.mem p.mem q.mem := by
  have ip : x.pc = y.pc := by rw [a.call.pc,b.call.pc,pc]
  have top : x.sp = y.sp := by rw [a.call.stack,b.call.stack,sp]
  obtain ⟨es,p,q,run,run',lim,res,res',paid,paid',scan,scan',release⟩ :=
    scan_pair (i := forResend i) (r := forResend r) c d left right
      (a.post.rebase f.space.valid) (b.post.rebase g.space.valid)
      f.space.valid g.space.valid f.counts g.counts pub ip top bind
  have loan := two.loan code
  rw [← layout] at loan
  rw [pub.layout] at res'
  obtain ⟨pt,sig,keyA,derived,sign,enc⟩ := f.packetProof
  obtain ⟨qt,tag,keyB,derived',sign',enc'⟩ := g.packetProof
  have aligned : p.spAligned = true := by
    simp [State.spAligned,res.abi.sp,a.call.stack]
    exact one.aligned
  have aligned' : q.spAligned = true := by
    simp [State.spAligned,res'.abi.sp,b.call.stack]
    exact two.aligned
  have first := a.finish f.pending keyA derived sign enc scan res (one.loan code)
    aligned (read _ _ run)
  have second := b.finish g.pending keyB derived' sign' enc' scan' res' loan
    aligned' (read' _ _ run')
  refine ⟨es,p,q,run,run',lim,paid,paid',first,second,?_,release⟩
  rw [first.trace,second.trace,lr,pc,sp]

end Discv5.OnWhoareyou.ARM64
