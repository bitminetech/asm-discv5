import ImportedProofs.Secp256k1Sign.DatagramArrivalRISCV64
import ImportedProofs.Secp256k1Sign.DatagramWhoLookup
import Equal.Discv5OnWhoareyouRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open OnDatagram (Buffers Delivery ChallengeInput Delivered)
open SendMessage (Word)
open LeanRV64D
open Crypto.RISCV64 (Addr)
set_option maxHeartbeats 3800000
set_option maxRecDepth 50000

variable {p : Parameters} {a c : Invocation p} {u v : Journey}

structure DatagramCall (a : Invocation p) (z : Journey) : Prop where
  run : Ran a z
  result : Agrees a z
  returned : Returns a z
  safe : Safe a z
  bound : Bounded a z
  concurrent : Concurrent a z
  localOnly : NoOS a z

theorem Ran.datagram (h : Ran a u) : DatagramCall a u :=
  ⟨h,h.agrees,h.returns,h.safe,h.bounded,h.concurrent,h.no_os⟩

theorem SamePublic.datagram (h : SamePublic a c) :
    ∃ u v, DatagramCall a u ∧ DatagramCall c v ∧ trace a u = trace c v ∧
      Released a c u v ∧ ∀ cost : _ → Nat, cost (trace a u) = cost (trace c v) := by
  obtain ⟨u,v,one,two,eq,_,_,release⟩ := h.paired
  exact ⟨u,v,one.datagram,two.datagram,eq,release,fun f => congrArg f eq⟩

private theorem reg_eq {z : Option Addr} {v : Addr} (eq : z.map id = some v) : z = some v := by
  rwa [Option.map_id] at eq

variable {l : OnDatagram.RISCV64.LinkLayout} {ip sp : Word} {b : Buffers}
  {i : OnDatagram.Input} {d : Delivery} {nonce seq} {place : Bucket.RISCV64.Placement}

theorem serve_datagram (a : Invocation p)
    (h : OnDatagram.RISCV64.Entered l ip sp b i d place a.runtime.entered)
    (tag : d.header.authdata = .whoareyou nonce seq)
    (work : a.input.layout.scratch.base = b.scratch)
    (mem : a.input.mem = (PacketEncode.RISCV64.ramView place a.runtime.entered)) :
    ChallengeInput d a.input ∧
    ∃ z, DatagramCall a z ∧
      let t := z.out a.runtime p.plan a.input
      t.pc = OnDatagram.RISCV64.resume ip .whoareyou ∧ t.reg 2 = sp ∧
      OnDatagram.RISCV64.rejoin .whoareyou t = {t with pc := ip+192} := by
  have data : OnDatagram.Delivered b i d a.input.mem := by rw [mem];exact h.data
  have auth := data.challenge_input (x := a.input) work tag
  obtain ⟨z,run,_⟩ := _root_.RISCV64.discv5_on_whoareyou.equal.reference p a
  have call := Ran.datagram run
  have abi := call.returned
  let t := z.out a.runtime p.plan a.input
  have back := h.back
  rw [auth.target] at back
  have view := a.resources.opening.start.mapped.regs
  have pc : t.pc = OnDatagram.RISCV64.resume ip .whoareyou := abi.continuation.trans
    (Option.some.inj ((reg_eq (view.gprs 1)).symm.trans back))
  have stack : t.reg 2 = sp := abi.stack.trans
    (Option.some.inj ((reg_eq (view.gprs 2)).symm.trans h.stack))
  exact ⟨auth,z,call,pc,stack,OnDatagram.RISCV64.rejoin_effect ip .whoareyou t pc⟩

end Discv5.OnWhoareyou.RISCV64
