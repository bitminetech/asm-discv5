import ImportedProofs.Secp256k1Sign.DatagramArrivalARM64
import ImportedProofs.Secp256k1Sign.DatagramWhoLookup
import Equal.Discv5OnWhoareyouARM64

namespace Discv5.OnWhoareyou.ARM64

open OnDatagram (Buffers Delivery ChallengeInput Delivered)
open SendMessage (Word)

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

variable {l : OnDatagram.ARM64.LinkLayout} {ip sp : Word} {b : Buffers}
  {i : OnDatagram.Input} {d : Delivery} {nonce seq}

theorem serve_datagram (a : Invocation p)
    (h : OnDatagram.ARM64.Entered l ip sp b i d a.cpu)
    (tag : d.header.authdata = .whoareyou nonce seq)
    (work : a.input.layout.scratch.base = b.scratch)
    (mem : a.input.mem = a.cpu.mem) :
    ChallengeInput d a.input ∧
    ∃ z, DatagramCall a z ∧
      let t := z.out p.link a.input
      t.pc = OnDatagram.ARM64.resume ip .whoareyou ∧ t.sp = sp ∧
      OnDatagram.ARM64.rejoin l .whoareyou t = {t with pc := ip+216} := by
  have data : OnDatagram.Delivered b i d a.input.mem := by rw [mem];exact h.data
  have auth := data.challenge_input (x := a.input) work tag
  obtain ⟨z,run,_⟩ := _root_.ARM64.discv5_on_whoareyou.equal.reference p a
  have call := Ran.datagram run
  have abi := call.returned
  let t := z.out p.link a.input
  have back := h.back
  rw [auth.target] at back
  have pc : t.pc = OnDatagram.ARM64.resume ip .whoareyou := abi.pc.trans back
  have stack : t.sp = sp := abi.stack.trans h.stack
  exact ⟨auth,z,call,pc,stack,OnDatagram.ARM64.rejoin_effect l ip .whoareyou t pc⟩

end Discv5.OnWhoareyou.ARM64
