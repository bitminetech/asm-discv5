import ImportedProofs.Secp256k1Sign.DatagramPhaseX86_64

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
variable {base stack : Word} {A : Authority}

structure FrontGrants (A : Authority) (l : LinkLayout) (s t u : Cpu) : Prop where
  sep : ∀ p, A.executable p → ¬A.writable p
  push : Push A (s.regs.rsp-56)
  enter : DataGrants A (block l .entry) s
  family : DataGrants A (block l .family) t
  clear : familyWord t = 4#64 → DataGrants A (block l .clear) (execute familyTest t)
  packet : DataGrants A (block l .packet) (normalized t)
  decode : DataGrants A (block l .decode) u

def FamilyRun (A : Authority) (l : LinkLayout) (t : Cpu) :=
  LocalRun A l .family t ∧ (familyWord t = 4#64 → LocalRun A l .clear (execute familyTest t))

theorem FrontFields.normalize (a : FrontFields base stack b i s t u)
    (code : Installed l A.executable base t) (can : canonical (base+61) = true)
    (ok : FrontGrants A l s t u) :
    FamilyRun A l t ∧ Installed l A.executable base (normalized t) := by
  obtain ⟨_,_,live,_⟩ := family_effect t _ a.test.pc a.test.live can
  obtain ⟨first,mid⟩ := a.test.run rfl code ok.sep ok.family live
  have next := a.stage.live
  by_cases four : familyWord t = 4#64
  · simp only [normalized,if_pos four] at next ⊢
    obtain ⟨second,last⟩ := (a.clear four).run rfl mid ok.sep (ok.clear four) next
    exact ⟨⟨first,fun _ => second⟩,last⟩
  · simp only [normalized,if_neg four]
    exact ⟨⟨first,fun h => False.elim (four h)⟩,mid⟩

structure FrontRun (A : Authority) (l : LinkLayout) (base : Word) (s t u : Cpu) : Prop where
  enter : LocalRun A l .entry s
  first : CallRun A l base .copyEndpoint (execute prepare s)
  test : FamilyRun A l t
  stage : LocalRun A l .packet (normalized t)
  second : CallRun A l base .copyPacket (execute packetArgs (normalized t))
  decode : LocalRun A l .decode u
  last : CallRun A l base .packetDecode (execute decodeArgs u)

theorem CopiedPacket.front (p : CopiedPacket l b i f g s t u xs ys)
    (ok : FrontGrants A l s t u) (hit : canonical (target l s.rip .packetDecode) = true)
    (code : Installed l A.executable s.rip s)
    (endpoint : TextApart l s.rip (b.scratch+32) 32)
    (packet : TextApart l s.rip (b.scratch+8104) i.packet.size) :
    FrontRun A l s.rip s t u ∧ Installed l A.executable s.rip (toDecoder l u) := by
  have a := p.fields
  obtain ⟨enter,first⟩ := a.enter.run rfl code ok.sep ok.enter a.first.live
  obtain ⟨call,text⟩ := a.first.call first ok.sep ok.push p.start.endpoint
  have left := p.start.first.loaded (A := A) p.first text endpoint
  obtain ⟨test,mid⟩ := a.normalize left p.start.branch ok
  obtain ⟨stage,second⟩ := a.stage.run rfl mid ok.sep ok.packet a.second.live
  obtain ⟨copy,more⟩ := a.second.call second ok.sep ok.push p.start.packet
  have ready := p.start.prepare p.first p.entry
  have right := ready.next.loaded (A := A) p.second more packet
  obtain ⟨args,last⟩ := a.decode.run rfl right ok.sep ok.decode a.last.live
  obtain ⟨jump,out⟩ := a.last.call last ok.sep ok.push hit
  exact ⟨⟨enter,call,test,stage,copy,args,jump⟩,out⟩

end Discv5.OnDatagram.X86_64
