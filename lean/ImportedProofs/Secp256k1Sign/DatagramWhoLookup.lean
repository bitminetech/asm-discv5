import ImportedProofs.Secp256k1Sign.DatagramWhoData

namespace Discv5.OnDatagram

open OnWhoareyou (slots waiting find remoteSequence challenge)

def matchedRequest (d : Delivery) (x : OnWhoareyou.Input) : Option Nat := do
  let j ← RequestFind.reference (slots x) (fun k => d.header.nonce.toArray[k]!.toBitVec)
  if (slots x j).marker = 1 then some j else none

structure ChallengeInput (d : Delivery) (x : OnWhoareyou.Input) : Prop where
  target : d.destination = .whoareyou
  matchSlot : waiting x = matchedRequest d x
  sequence : ∀ nonce seq, d.header.authdata = .whoareyou nonce seq → remoteSequence x = seq.toBitVec
  signed : challenge x = Vector.ofFn (fun j : Fin 63 => (opening d.header).associated[j.val]!)

theorem Delivered.challenge_input {b : Buffers} {i : Input} {d : Delivery} {x : OnWhoareyou.Input}
    {nonce seq} (h : Delivered b i d x.mem) (work : x.layout.scratch.base = b.scratch)
    (tag : d.header.authdata = .whoareyou nonce seq) : ChallengeInput d x := by
  have eq : find x = RequestFind.reference (slots x) (fun k => d.header.nonce.toArray[k]!.toBitVec) :=
    h.lookup work x.send
  refine ⟨?_,?_,fun _ _ t => h.sequence work x.send t,h.who_challenge work x.send tag⟩
  · rw [Delivery.destination,tag]; rfl
  · rw [waiting,eq]; rfl

end Discv5.OnDatagram
