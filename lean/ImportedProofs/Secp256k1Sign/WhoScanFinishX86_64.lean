import ImportedProofs.Secp256k1Sign.WhoAtScanX86_64
import ImportedProofs.Secp256k1Sign.WhoScanInput

namespace Discv5.OnWhoareyou.X86_64

open Discv5.Baseline
open Discv5.RequestsResend (Releases)
open Discv5.RequestsResend.X86_64
open RequestDispatch (record)
open X86
open Crypto.X86_64 (byteView)

set_option maxRecDepth 44000
set_option maxHeartbeats 3200000

open EthLibIdentity.Networking.Discv5 (SessionKeys)
open RequestsResend (Counts)


open Crypto.HMACSHA256.X86_64 (savedBase)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

variable {i r : Input} {j : Fin 32} {l : LinkLayout} {code : Address → Prop}
    {s t u v x y : Cpu} {key key' : SessionKeys} {out out' : PacketEncode.Output}

structure ScanReturn (s : Cpu) (i : Input) : Prop where
  arch : i.layout.isa = .x86_64
  top : i.layout.childSP = s.regs.rsp - 64
  live : s.ms = none
  back : canonical (returnPC s) = true

theorem ScanReturn.loan (h : ScanReturn s i) (code : Address → Prop) :
    ∀ b < 56, scanLoan i.layout code (savedBase s + BitVec.ofNat 64 b) := by
  intro b hb
  have owns : i.layout.own = 72 := by rw [SendMessage.Layout.own,h.arch]
  have link : i.layout.linkBytes = 8 := by rw [SendMessage.Layout.linkBytes,h.arch];rfl
  refine .inr ⟨16+b,by omega,by omega,?_⟩
  rw [h.top,BitVec.ofNat_add]
  change s.regs.rsp - 48#64 + _ = _
  bv_omega

attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference PacketEncode.reference

theorem AtScan.pair {auth aux : MsgFinish.X86_64.Authority} (a : AtScan l s i j key out u x)
    (b : AtScan l t r j key' out' v y)
    (c : Driver (forResend i).layout (forwarded i key out) j (scanLoan i.layout code) x)
    (d : Driver (forResend i).layout (forwarded r key' out') j (scanLoan i.layout code) y)
    (left : Boundary auth c) (right : Boundary aux d)
    (f : ScanInput i j key out code) (g : ScanInput r j key' out' code)
    (pub : ResendPublic (forResend i) (forResend r) j (forwarded i key out) (forwarded r key' out'))
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp)
    (bind : ∀ j, (c j).bind = (d j).bind)
    (layout : i.layout = r.layout) (one : ScanReturn s i) (two : ScanReturn t r) :
    ∃ es p q, Execution c es p ∧ Execution d es q ∧ es.length ≤ 354 ∧
      Settlement auth c es p ∧ Settlement aux d es q ∧
      Sent l s i (scanLoan i.layout code) p ∧ Sent l t r (scanLoan i.layout code) q ∧
      parentTrace (block l .exit) p = parentTrace (block l .exit) q ∧
      Releases (forResend i).layout (scanLoan i.layout code)
        (RequestsResend.reference i.mem (forResend i).layout (forwarded i key out) (request i j.val))
        (RequestsResend.reference r.mem (forResend r).layout (forwarded r key' out') (request r j.val))
        (byteView x.mem) (byteView y.mem) (byteView p.mem) (byteView q.mem) := by
  have ip : x.rip = y.rip := by rw [a.call.pc,b.call.pc,pc]
  have top : x.regs.rsp = y.regs.rsp := by rw [a.call.stack,b.call.stack,sp]
  obtain ⟨es,p,q,run,run',lim,res,res',paid,paid',scan,scan',release⟩ :=
    scan_pair (i := forResend i) (r := forResend r) c d left right
      (a.post.rebase f.space.valid) (b.post.rebase g.space.valid)
      f.space.valid g.space.valid f.counts g.counts pub ip top bind
  have loan := two.loan code
  rw [← layout] at loan
  rw [pub.layout] at res'
  obtain ⟨pt,sig,keyA,derived,sign,enc⟩ := f.packetProof
  obtain ⟨qt,tag,keyB,derived',sign',enc'⟩ := g.packetProof
  have first := a.finish f.pending keyA derived sign enc scan res (one.loan code)
    one.live one.back
  have second := b.finish g.pending keyB derived' sign' enc' scan' res' loan
    two.live two.back
  refine ⟨es,p,q,run,run',lim,paid,paid',first,second,?_,release⟩
  rw [first.trace,second.trace,badExit,badExit,pc,sp]

end Discv5.OnWhoareyou.X86_64
