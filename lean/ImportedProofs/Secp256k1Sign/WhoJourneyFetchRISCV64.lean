import ImportedProofs.Secp256k1Sign.WhoReplyFetchRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory NativeEffects)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z y : RegisterMachine} {s t : CPU} {i : Input} {j : Nat} {idx : Fin 32}
    {xs : List RequestFind.RISCV64.Access} {pt : Vector UInt8 33} {keys : SessionKeys}
    {sig : ByteArray} {code : Addr → Prop}

variable {K : HandshakePlan} {w : Journey}

private theorem answer_order (i : Input) :
    path (.packet (older i) true) = drawBlocks ++
      ((OnWhoareyou.invoke .copyLocal ++ OnWhoareyou.invoke .copyRemote ++ OnWhoareyou.invoke .derive ++ [.test .derived]) ++
      ((OnWhoareyou.invoke .sign ++ [.test .signed]) ++ answerBlocks i)) := by
  unfold answerBlocks senderBlocks sequenceBlocks
  cases older i <;> rfl

theorem Performed.fetches (run : Performed r K i code w) :
    Fetches r (path (route i)) (w.localEvents r K i) := by
  rw [run.route_eq.2]
  cases w with
  | idle v =>
    have eq : path ((Journey.idle v).taken i) = lookupBlocks i ++ [.exit] := by
      unfold lookupBlocks Journey.taken
      cases (find i).isSome <;> rfl
    rw [eq]
    exact run.1.fetches
  | answer j v out =>
    change AnswerRun r K i j code v out at run
    have key := run.outcome
    rw [Journey.localEvents.eq_def]
    dsimp only
    rcases out with _ | ⟨pt,a,result⟩
    · obtain ⟨_,bad⟩ := key
      exact run.checked.fetches.append (.single bad.path)
    have derived := key.rest.outcome
    rcases result with _ | ⟨keys,b,response⟩
    · obtain ⟨_,bad⟩ := derived
      exact run.checked.fetches.append (key.kdf.fetches.append (.single bad.executed))
    have signed := derived.rest.outcome
    rcases response with _ | ⟨sig,v⟩
    · obtain ⟨_,bad⟩ := signed
      exact run.checked.fetches.append
        (key.kdf.fetches.append (derived.signed.fetches.append (.single bad.executed)))
    rw [Journey.taken,answer_order]
    exact run.checked.fetches.append
      (key.kdf.fetches.append (derived.signed.fetches.append signed.fetches))

end Discv5.OnWhoareyou.RISCV64
