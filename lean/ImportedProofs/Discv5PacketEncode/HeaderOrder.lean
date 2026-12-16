import ImportedProofs.Discv5PacketEncode.Field

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

/-- Common control points for the clear-header path, from the first
    copy through the last byte preceding the descriptor stores. -/
inductive HeaderPoint where
  | iv | protocol | version | nonce | width | identity | sender | afterSender | authWidths | signature | ephemeral | record | skip | idNonce | sequence | publish
  deriving DecidableEq

/-- The source PC order is fixed by the public flag. The two outcomes of
    a branch share a source and carry their own tested condition. -/
def headerOrder (flag : UInt64) : List HeaderPoint :=
  [.iv,.protocol,.version,.nonce,.width,.identity] ++
    if flag = 1 then [.idNonce,.sequence]
    else if flag = 2 then
      [.sender,.afterSender,.authWidths,.signature,.ephemeral,.record,.skip]
    else [.sender,.afterSender]

inductive HeaderStep (l : Layout) (i : Input) (a : Authdata) :
    HeaderPoint → List UInt8 → HeaderPoint → List UInt8 → Prop where
  | iv {xs} (pos : 552 + xs.length = 552) :
      HeaderStep l i a .iv xs .protocol (xs ++ Field.clearIV.bytes i)
  | protocol {xs} (pos : 552 + xs.length = 568) :
      HeaderStep l i a .protocol xs .version (xs ++ [100,105,115,99,118,53])
  | version {xs} (pos : 552 + xs.length = 574) :
      HeaderStep l i a .version xs .nonce (xs ++ [0,1,UInt8.ofNat i.flag.toNat])
  | nonce {xs} (pos : 552 + xs.length = 577) :
      HeaderStep l i a .nonce xs .width (xs ++ Field.nonce.bytes i)
  | width {xs} (pos : 552 + xs.length = 589) :
      HeaderStep l i a .width xs .identity (xs ++ (EthLibPacket.Base.ByteOrder.toBE 2 (authLength a)).toList)
  | regular {xs} (use : i.flag ≠ 1) :
      HeaderStep l i a .identity xs .sender xs
  | challenge {xs} (use : i.flag = 1) :
      HeaderStep l i a .identity xs .idNonce xs
  | sender {xs} (use : Field.sender.active l i) (pos : 552 + xs.length = 591) :
      HeaderStep l i a .sender xs .afterSender (xs ++ Field.sender.bytes i)
  | message {xs} (use : i.flag ≠ 2) :
      HeaderStep l i a .afterSender xs .publish xs
  | handshake {xs} (use : i.flag = 2) :
      HeaderStep l i a .afterSender xs .authWidths xs
  | authWidths {xs} (pos : 552 + xs.length = 623) :
      HeaderStep l i a .authWidths xs .signature (xs ++ [64,33])
  | signature {xs} (use : l.recordUsed i) (pos : 552 + xs.length = 625) :
      HeaderStep l i a .signature xs .ephemeral (xs ++ Field.signature.bytes i)
  | ephemeral {xs} (use : l.recordUsed i) (pos : 552 + xs.length = 689) :
      HeaderStep l i a .ephemeral xs .record (xs ++ Field.ephemeral.bytes i)
  | record {xs} (use : l.recordUsed i) (pos : 552 + xs.length = 722) :
      HeaderStep l i a .record xs .skip (xs ++ i.record.data.toList)
  | skip {xs} :
      HeaderStep l i a .skip xs .publish xs
  | idNonce {xs} (use : i.flag = 1) (pos : 552 + xs.length = 591) :
      HeaderStep l i a .idNonce xs .sequence (xs ++ Field.idNonce.bytes i)
  | sequence {xs} (use : i.flag = 1) (pos : 552 + xs.length = 607) :
      HeaderStep l i a .sequence xs .publish (xs ++ (EthLibPacket.Base.ByteOrder.toBE 8 i.sequence.toNat).toList)

inductive HeaderRoute (l : Layout) (i : Input) (a : Authdata) :
    HeaderPoint → List UInt8 → List HeaderPoint → HeaderPoint → List UInt8 → Prop where
  | done {p xs} : HeaderRoute l i a p xs [] p xs
  | step {p xs q ys tail r zs} (first : HeaderStep l i a p xs q ys)
      (rest : HeaderRoute l i a q ys tail r zs) :
      HeaderRoute l i a p xs (p :: tail) r zs

variable {l : Layout} {i : Input} {a : Authdata}

private theorem common_path :
    HeaderRoute l i a .iv [] [.iv,.protocol,.version,.nonce,.width] .identity
      (i.iv.toList ++ [100,105,115,99,118,53,0,1,UInt8.ofNat i.flag.toNat] ++
        i.nonce.toList ++ (EthLibPacket.Base.ByteOrder.toBE 2 (authLength a)).toList) := by
  refine .step (.iv rfl) (.step (.protocol ?_) (.step (.version ?_)
    (.step (.nonce ?_) (.step (.width ?_) ?_))))
  all_goals simp only [Field.bytes,List.length_append,List.length_cons,List.length_nil,
    Vector.length_toList,List.nil_append,List.append_assoc,List.cons_append]
  exact .done

theorem HeaderRoute.join {p xs q ys r zs ps qs}
    (h : HeaderRoute l i a p xs ps q ys) (k : HeaderRoute l i a q ys qs r zs) :
    HeaderRoute l i a p xs (ps ++ qs) r zs := by
  induction h with
  | done => exact k
  | step first _ ih => exact .step first (ih k)

theorem header_route (ok : prepare i = .ok a) (record : i.flag = 2 → l.recordUsed i) :
    HeaderRoute l i a .iv [] (headerOrder i.flag) .publish (i.iv.toList ++ headerBytes i a) := by
  have checked := (prepared ok).1
  unfold headerOrder
  refine (common_path (l := l) (i := i) (a := a)).join ?_
  unfold authdata at checked
  split at checked
  · rename_i zero
    cases checked
    rw [if_neg (by simp [zero]),if_neg (by simp [zero])]
    refine .step (.regular (by simp [zero])) (.step (.sender (.inl zero) ?_)
      (.step (.message (by simp [zero])) ?_))
    · simp
    · simp only [headerBytes,authBytes,Field.bytes,List.append_assoc]
      exact .done
  split at checked
  · rename_i one
    cases checked
    rw [if_pos one]
    refine .step (.challenge one) (.step (.idNonce one ?_) (.step (.sequence one ?_) ?_))
    · simp
    · simp [Field.bytes]
    · simp only [headerBytes,authBytes,Field.bytes,List.append_assoc]
      exact .done
  split at checked
  · rename_i use
    cases checked
    have two := use.1
    have active := record two
    rw [if_neg (by simp [two]),if_pos two]
    refine .step (.regular (by simp [two])) (.step (.sender (.inr two) ?_)
      (.step (.handshake two) (.step (.authWidths ?_) (.step (.signature active ?_)
      (.step (.ephemeral active ?_) (.step (.record active ?_) (.step .skip ?_)))))))
    all_goals try solve | simp [Field.bytes]
    simp only [headerBytes,authBytes,Field.bytes,List.append_assoc]
    exact .done
  contradiction

end Discv5.PacketEncode
