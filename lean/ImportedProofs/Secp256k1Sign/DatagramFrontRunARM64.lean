import ImportedProofs.Secp256k1Sign.DatagramFrontTraceARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Completed Entry)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.PacketDecode.ARM64 (stackBuffer)
open Crypto.Baseline (Region)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] runDecoded Memory.read8 Memory.read64 normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : State}
  {xs ys : List Copy.ARM64.Observation}


open Discv5.Copy.ARM64 (Within)
variable {base stack : Word} {part : Block} {e : Edge}

def TextApart (l : LinkLayout) (base dst : Word) (n : Nat) :=
  ∀ j < (image l base).code.length,
    ¬Within dst n ((image l base).base + BitVec.ofNat 64 j)

theorem MoveEntry.loaded {c : CopySite} (a : MoveEntry c s) (run : Completed s t xs)
    (code : (image l base).CodeLoaded s.mem) (off : TextApart l base c.dst c.bytes) :
    (image l base).CodeLoaded t.mem := by
  have frame := (_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ a.ready run).2.1
  rw [a.dst,a.length] at frame
  obtain ⟨align,fit,bytes⟩ := codeLoaded_iff.mp code
  refine codeLoaded_iff.mpr ⟨align,fit,?_⟩
  intro j hj
  simpa only [Memory.read8,Memory.perm,Memory.isLazyFree,frame _ (off j hj)] using bytes j hj

def LocalRun (l : LinkLayout) (base : Word) (part : Block) (s : State) :=
  Run l base s (decodedEvents (block l part) s) (runDecoded (block l part) s)

theorem AtSite.run (a : AtSite base stack part s) (code : (image l base).CodeLoaded s.mem)
    (done : (runDecoded (block l part) s).status = .Running) :
    LocalRun l base part s ∧ (image l base).CodeLoaded (runDecoded (block l part) s).mem := by
  have path := block_run l part base s a.pc code a.live done
  exact ⟨path,path.keeps_code code⟩

theorem AtSite.call (a : AtSite base stack (.call e) s) (code : (image l base).CodeLoaded s.mem) :
    LocalRun l base (.call e) s ∧
    (image l base).CodeLoaded (runDecoded (block l (.call e)) s).mem := by
  apply a.run code
  change (runDecoded [branch l e] s).status = _
  rw [call_effect l e base s a.pc]
  exact a.live

def FamilyRun (l : LinkLayout) (base : Word) (t : State) :=
  LocalRun l base .family t ∧ (familyWord t = 4#64 → LocalRun l base .clear (dispatch t))

theorem FrontFields.normalize (a : FrontFields base stack b i s t u)
    (code : (image l base).CodeLoaded t.mem) :
    FamilyRun l base t ∧ (image l base).CodeLoaded (normalized t).mem := by
  obtain ⟨_,_,live,_⟩ := family_effect t _ a.test.pc a.test.access
  obtain ⟨first,mid⟩ := a.test.run code (live.trans a.test.live)
  have next := a.stage.live
  by_cases four : familyWord t = 4#64
  · rw [normalized,if_pos four] at next ⊢
    have loaded : (image l base).CodeLoaded (dispatch t).mem := mid
    obtain ⟨second,last⟩ := (a.clear four).run loaded next
    exact ⟨⟨first,fun _ => second⟩,last⟩
  · rw [normalized,if_neg four]
    exact ⟨⟨first,fun h => False.elim (four h)⟩,mid⟩

structure FrontRun (l : LinkLayout) (base : Word) (s t u : State) : Prop where
  enter : LocalRun l base .entry s
  first : LocalRun l base (.call .copyEndpoint) (runDecoded prepare s)
  test : FamilyRun l base t
  stage : LocalRun l base .packet (normalized t)
  second : LocalRun l base (.call .copyPacket) (runDecoded packetArgs (normalized t))
  decode : LocalRun l base .decode u
  last : LocalRun l base (.call .packetDecode) (runDecoded decodeArgs u)

theorem CopiedPacket.front (p : CopiedPacket l b i s t u xs ys)
    (live : s.status = .Running) (read : BlockAccess u .decode)
    (code : (image l s.pc).CodeLoaded s.mem)
    (endpoint : TextApart l s.pc (b.scratch+32) 32)
    (packet : TextApart l s.pc (b.scratch+8104) i.packet.size) :
    FrontRun l s.pc s t u ∧ (image l s.pc).CodeLoaded (toDecoder l u).mem := by
  have a := p.fields live read
  obtain ⟨enter,first⟩ := a.enter.run code a.first.live
  obtain ⟨call,text⟩ := a.first.call first
  have left := p.start.first.loaded p.first text endpoint
  obtain ⟨test,mid⟩ := a.normalize left
  obtain ⟨stage,second⟩ := a.stage.run mid a.second.live
  obtain ⟨copy,more⟩ := a.second.call second
  have ready := p.start.prepare p.first p.transfer
  have right := ready.next.loaded p.second more packet
  obtain ⟨args,last⟩ := a.decode.run right a.last.live
  obtain ⟨jump,out⟩ := a.last.call last
  exact ⟨⟨enter,call,test,stage,copy,args,jump⟩,out⟩

end Discv5.OnDatagram.ARM64
