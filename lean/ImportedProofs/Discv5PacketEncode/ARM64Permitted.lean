import ImportedProofs.Discv5PacketEncode.ARM64HeaderCost
import ImportedProofs.Discv5PacketEncode.ARM64Supply
import ImportedProofs.Discv5PacketEncode.Borrow
import ImportedProofs.Discv5PacketEncode.StackTouch

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}


/-- Every data interval handed to a byte helper is a subregion of
    the original call. This includes the native return slot on x86. -/
def ChildKey.Permitted (l : Layout) (f : Discv5.PacketEncode.Frame)
    (text : Address → Prop) : ChildKey → Prop
  | .none => True
  | .copy _ d r n sp _ => Borrow l f text d r n ∧ sp = f.workingSP
  | .sequence d n sp _ => CopyTarget l f text ⟨d,n⟩ ∧ sp = f.workingSP

variable {h total : Nat} {t : State}

theorem header_permit {j : HeaderPoint}
    (w : Workspace l f i text)
    (ok : l.Correct i (.write h total))
    (literal : Crypto.Baseline.Region.Valid ⟨(base + protocolOffset),6⟩)
    (mapped : ∀ q, Region.Contains ⟨(base + protocolOffset),6⟩ q → text q)
    (used : j = .record → l.recordUsed i) :
    (headerKey base p l f j).Permitted l f text := by
  cases j with
  | iv => exact ⟨Borrow.field w ok .clearIV,rfl⟩
  | nonce => exact ⟨Borrow.field w ok .nonce,rfl⟩
  | sender => exact ⟨Borrow.field w ok .sender,rfl⟩
  | signature => exact ⟨Borrow.field w ok .signature,rfl⟩
  | ephemeral => exact ⟨Borrow.field w ok .ephemeral,rfl⟩
  | idNonce => exact ⟨Borrow.field w ok .idNonce,rfl⟩
  | protocol => exact ⟨Borrow.protocol w literal mapped,rfl⟩
  | record => exact ⟨Borrow.record w (used rfl),rfl⟩
  | sequence => exact ⟨Borrow.sequence w,rfl⟩
  | _ => trivial

theorem header_permitted {ps ops}
    (rel : Relocations base p calls)
    (w : Workspace l f i text)
    (ok : l.Correct i (.write h total))
    (literal : Crypto.Baseline.Region.Valid ⟨(base + protocolOffset),6⟩)
    (mapped : ∀ q, Region.Contains ⟨(base + protocolOffset),6⟩ q → text q)
    (used : ∀ j ∈ ps, j = .record → l.recordUsed i)
    (run : HeaderRun (HeaderBlock base p calls l f i a text) ps s ops t) :
    ∀ b ∈ ops, b.childKey.Permitted l f text := by
  induction run with
  | done => intro b mem; cases mem
  | step first _ ih =>
    intro b mem
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [first.child_key rel]
      exact header_permit w ok literal mapped (used _ List.mem_cons_self)
    · exact ih (fun j m => used j (List.mem_cons_of_mem _ m)) b tail

theorem SupplyBlock.permitted {j e}
    (w : Workspace l f i text)
    (ok : l.Correct i (.write h total)) (sizes : Buffers l i a)
    (run : SupplyBlock base p calls l f i a j s e t) :
    e.childKey.Permitted l f text := by
  rw [run.key]
  cases j with
  | iv => exact ⟨Borrow.field w ok .wireIV,rfl⟩
  | plain => exact ⟨Borrow.segment w sizes .plain,rfl⟩
  | masked => exact ⟨Borrow.segment w sizes .masked,rfl⟩
  | sealedBody => exact ⟨Borrow.segment w sizes .sealedBody,rfl⟩

end Discv5.PacketEncode.ARM64
