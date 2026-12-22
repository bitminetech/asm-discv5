import ImportedProofs.Secp256k1Sign.DatagramSavedX86_64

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

def Frozen (a : Landing d l s.rip (s.regs.rsp-64+8) b i (toDecoder l u))
    (env : a.entry.call.Environment) (q : Word) :=
  ¬a.entry.call.scope.exclusive q ∧
    ∀ j cpu, (env.memory j cpu).read q = cpu.mem.read q

theorem Routed.keep (p : Routed a env tick events v) (q : Word) (h : Frozen a env q) :
    v.mem.read q = (toDecoder l u).mem.read q := by
  have ran : NativeSchedule d a.entry.authority env tick (toDecoder l u) events v := p.run.ran
  exact ran.unwritten a.entry.entry.authorityScope q h.1 h.2

theorem Routed.loaded (p : Routed a env tick events v)
    (code : Installed l A.executable s.rip (toDecoder l u))
    (text : ∀ j < (bytes l).length, Frozen a env (s.rip + BitVec.ofNat 64 j)) :
    Installed l A.executable s.rip v :=
  ⟨code.fit,fun j hj => (p.keep _ (text j hj)).trans (code.loaded j hj),code.executable⟩

theorem Routed.drop (p : Routed a env tick events v) (h : Continuation a env tick)
    (copies : CopiedPacket l b i f g s t u xs ys) (bad : reference i = none)
    (ok : FrontGrants A l s t u) (hit : canonical (target l s.rip .packetDecode) = true)
    (code : Installed l A.executable s.rip s)
    (endpoint : TextApart l s.rip (b.scratch+32) 32)
    (packet : TextApart l s.rip (b.scratch+8104) i.packet.size)
    (text : ∀ j < (bytes l).length, Frozen a env (s.rip + BitVec.ofNat 64 j))
    (frame : ∀ j < 56, let q := savedBase s + BitVec.ofNat 64 j
      OutsideCopies b id q ∧ Frozen a env q)
    (targetOK : canonical (returnPC s) = true) (test : DataGrants A (block l .status) v)
    (leave : DataGrants A (block l .exit) (decideRoute l v)) :
    let w := decideRoute l v
    let z := execute (block l .exit) w
    FrontRun A l s.rip s t u ∧ RouteRun A l v ∧ LocalRun A l .exit w ∧
      Returned s w z ∧ z.mem = v.mem := by
  obtain ⟨front,loaded⟩ := copies.front ok hit code endpoint packet
  obtain ⟨pc,_,live,result,_⟩ := p.run.returned
  have no : v.regs.rax ≠ 0 := result ▸ (drop_status i).mpr bad
  obtain ⟨route,last⟩ := p.route h (p.loaded (A := A) loaded text) ok.sep test
    (fun yes => False.elim (no yes))
  have mem : (decideRoute l v).mem = v.mem := by
    simp only [decideRoute,if_neg no]
    exact (status_check l v s.rip live pc h.exit).2.2.2.1
  have top : (decideRoute l v).regs.rsp = s.regs.rsp-56 := by
    rw [p.selected.stack,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]
    rfl
  have saved := copies.saved (fun j hj => (frame j hj).1) hit
  have stack : RecordBuild.X86_64.Saved s (decideRoute l v) := by
    intro j hj
    rw [mem]
    exact (p.keep _ (frame j hj).2).trans (saved j hj)
  obtain ⟨path,abi,keep⟩ := finish copies.start.live (p.dropped bad).1 top p.selected.live
    targetOK stack last ok.sep leave
  exact ⟨front,route,path,abi,keep.trans mem⟩

end Discv5.OnDatagram.X86_64
