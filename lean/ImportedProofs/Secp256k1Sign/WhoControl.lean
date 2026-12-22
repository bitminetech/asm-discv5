import Models.Discv5OnWhoareyouImage
import ImportedProofs.Secp256k1Sign.WhoResponse

namespace Discv5.OnWhoareyou

open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 2900000
set_option maxRecDepth 40000
attribute [local irreducible] find slots ephemeral publicKey DeriveKeys.reference
  IDSign.reference PacketEncode.reference RequestsResend.reference SendPacket.reference

inductive Route where
  | miss | duplicate | badKey | badDerivation | badSignature
  | packet (attach sent : Bool)
  deriving DecidableEq, Repr

def older (i : Input) := decide ((remoteSequence i).toNat < (sequence i).toNat)

def route (i : Input) : Route :=
  match find i with
  | none => .miss
  | some j =>
    if (slots i j).marker = 1 then
      match publicKey (ephemeral i) with
      | none => .badKey
      | some pub =>
        match DeriveKeys.reference (derivation i j) with
        | none => .badDerivation
        | some keys =>
          match IDSign.reference (signing i pub) with
          | .error _ => .badSignature
          | .ok sig =>
            match PacketEncode.reference (packet i j pub keys sig) with
            | .error _ => .packet (older i) false
            | .ok _ => .packet (older i) true
    else .duplicate

inductive Gate where
  | found | pending | key | derived | signed | attach | encoded
  deriving DecidableEq, Repr

inductive Block where
  | args (e : Edge)
  | call (e : Edge)
  | test (g : Gate)
  | exit
  deriving DecidableEq, Repr

def invoke (e : Edge) : List Block := [.args e,.call e]

def searchBlocks := invoke .findRequest ++ [.test .found]
def matched := searchBlocks ++ [.test .pending]
def drawBlocks := matched ++ invoke .drawKey ++ invoke .publicKey ++ [.test .key]
def keyBlocks := drawBlocks ++ invoke .copyLocal ++ invoke .copyRemote ++
  invoke .derive ++ [.test .derived]
def signBlocks := keyBlocks ++ invoke .sign ++ [.test .signed]
def prepare := signBlocks ++ invoke .copyPoint ++ invoke .install ++ invoke .drawIV ++
  invoke .copyId ++ invoke .storeCounter ++ invoke .drawTail ++ [.test .attach]
def encodeBlocks := invoke .message ++ invoke .encode ++ [.test .encoded]
def sendBlocks := invoke .send ++ invoke .copyNonce ++ invoke .resend

def path : Route → List Block
  | .miss => searchBlocks ++ [.exit]
  | .duplicate => matched ++ [.exit]
  | .badKey => drawBlocks ++ [.exit]
  | .badDerivation => keyBlocks ++ [.exit]
  | .badSignature => signBlocks ++ [.exit]
  | .packet includeRecord ok => prepare ++ (if includeRecord then invoke .copyRecord else []) ++
      encodeBlocks ++ (if ok then sendBlocks else []) ++ [.exit]

def order := path (.packet true true)

def Block.edge : Block → Option Edge
  | .call e => some e
  | _ => none

def calls (r : Route) := (path r).filterMap Block.edge

theorem full : calls (.packet true true) = edges := rfl

theorem path_inside (r : Route) : (path r).Sublist order := by
  cases r with
  | packet a b => cases a <;> cases b <;> decide +kernel
  | _ => decide +kernel

theorem all_blocks (b : Block) : b ∈ order := by
  cases b with
  | args e | call e => cases e <;> decide +kernel
  | test g => cases g <;> decide +kernel
  | exit => decide +kernel

theorem no_retries (r : Route) : (calls r).Nodup :=
  List.Nodup.sublist ((path_inside r).filterMap Block.edge) (by decide +kernel)

theorem draw_iff (r : Route) :
    .drawKey ∈ calls r ↔ r ≠ .miss ∧ r ≠ .duplicate := by
  cases r with
  | packet a b => cases a <;> cases b <;> decide +kernel
  | _ => decide +kernel

theorem publication_iff (r : Route) :
    (.send ∈ calls r ↔ ∃ a, r = .packet a true) ∧
    (.resend ∈ calls r ↔ .send ∈ calls r) ∧
    (.install ∈ calls r ↔ ∃ a b, r = .packet a b) := by
  cases r with
  | packet a b => cases a <;> cases b <;> decide +kernel
  | _ => decide +kernel

variable {i : Input} {j : Nat} {pub : Vector UInt8 33} {keys : SessionKeys}
  {sig : ByteArray}

theorem route_miss (h : find i = none) : route i = .miss ∧ reference i = [] := by
  refine ⟨by rw [route,h],ignored ?_⟩
  simp only [waiting,h,Option.bind_eq_bind,Option.bind]

theorem route_duplicate (h : find i = some j) (done : (slots i j).marker ≠ 1) :
    route i = .duplicate ∧ reference i = [] :=
  ⟨by simp only [route,h,if_neg done],answered_once h done⟩

theorem route_key (w : waiting i = some j) (bad : publicKey (ephemeral i) = none) :
    route i = .badKey ∧ reference i = [.advance (afterKey i)] := by
  obtain ⟨hit,live⟩ := waiting_iff.mp w
  exact ⟨by simp only [route,hit,if_pos live,bad],by rw [reference,w,bad]⟩

theorem route_derivation (w : waiting i = some j) (valid : publicKey (ephemeral i) = some pub)
    (bad : DeriveKeys.reference (derivation i j) = none) : route i = .badDerivation := by
  obtain ⟨hit,live⟩ := waiting_iff.mp w
  simp only [route,hit,if_pos live,valid,bad]

theorem route_signature {err} (w : waiting i = some j) (valid : publicKey (ephemeral i) = some pub)
    (derived : DeriveKeys.reference (derivation i j) = some keys)
    (failed : IDSign.reference (signing i pub) = .error err) : route i = .badSignature := by
  obtain ⟨hit,live⟩ := waiting_iff.mp w
  simp only [route,hit,if_pos live,valid,derived,failed]

theorem route_packet (w : waiting i = some j) (valid : publicKey (ephemeral i) = some pub)
    (derived : DeriveKeys.reference (derivation i j) = some keys)
    (success : IDSign.reference (signing i pub) = .ok sig) :
    route i = .packet (older i) (PacketEncode.reference (packet i j pub keys sig)).isOk := by
  obtain ⟨hit,live⟩ := waiting_iff.mp w
  simp only [route,hit,if_pos live,valid,derived,success]
  cases PacketEncode.reference (packet i j pub keys sig) <;> rfl

end Discv5.OnWhoareyou
