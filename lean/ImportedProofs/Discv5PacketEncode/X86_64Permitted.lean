import ImportedProofs.Discv5PacketEncode.X86_64HeaderCost
import ImportedProofs.Discv5PacketEncode.X86_64Supply
import ImportedProofs.Discv5PacketEncode.Borrow
import ImportedProofs.Discv5PacketEncode.StackTouch

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}


/-- Every data interval handed to a byte helper is a subregion of
    the original call. This includes the native return slot on x86. -/
def ChildKey.Permitted (l : Layout) (f : Discv5.PacketEncode.Frame)
    (text : Address → Prop) : ChildKey → Prop
  | .none => True
  | .copy _ d r n sp _ => Borrow l f text d r n ∧ Touch.Allowed l f text (.data true sp 8)
  | .sequence d n sp _ => CopyTarget l f text ⟨d,n⟩ ∧ Touch.Allowed l f text (.data true sp 8)

variable {h total : Nat} {t : Cpu}

theorem header_permit {j : HeaderPoint}
    (w : Workspace l f i text) (arch : f.isa = .x86_64)
    (ok : l.Correct i (.write h total))
    (literal : Crypto.Baseline.Region.Valid ⟨(base + BitVec.ofNat 64 protocolOffset),6⟩)
    (mapped : ∀ q, Region.Contains ⟨(base + BitVec.ofNat 64 protocolOffset),6⟩ q → text q)
    (used : j = .record → l.recordUsed i) :
    (headerKey base p l f j).Permitted l f text := by
  cases j with
  | iv => exact ⟨Borrow.field w ok .clearIV,Touch.Allowed.calleeLink w arch⟩
  | nonce => exact ⟨Borrow.field w ok .nonce,Touch.Allowed.calleeLink w arch⟩
  | sender => exact ⟨Borrow.field w ok .sender,Touch.Allowed.calleeLink w arch⟩
  | signature => exact ⟨Borrow.field w ok .signature,Touch.Allowed.calleeLink w arch⟩
  | ephemeral => exact ⟨Borrow.field w ok .ephemeral,Touch.Allowed.calleeLink w arch⟩
  | idNonce => exact ⟨Borrow.field w ok .idNonce,Touch.Allowed.calleeLink w arch⟩
  | protocol => exact ⟨Borrow.protocol w literal mapped,Touch.Allowed.calleeLink w arch⟩
  | record => exact ⟨Borrow.record w (used rfl),Touch.Allowed.calleeLink w arch⟩
  | sequence => exact ⟨Borrow.sequence w,Touch.Allowed.calleeLink w arch⟩
  | _ => trivial

theorem header_permitted {ps ops}
    (rel : Relocations base p calls)
    (w : Workspace l f i text) (arch : f.isa = .x86_64)
    (ok : l.Correct i (.write h total))
    (literal : Crypto.Baseline.Region.Valid ⟨(base + BitVec.ofNat 64 protocolOffset),6⟩)
    (mapped : ∀ q, Region.Contains ⟨(base + BitVec.ofNat 64 protocolOffset),6⟩ q → text q)
    (used : ∀ j ∈ ps, j = .record → l.recordUsed i)
    (run : HeaderRun (HeaderBlock base p calls g l f i a text) ps s ops t) :
    ∀ b ∈ ops, b.childKey.Permitted l f text := by
  induction run with
  | done => intro b mem; cases mem
  | step first _ ih =>
    intro b mem
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [first.child_key rel]
      exact header_permit w arch ok literal mapped (used _ List.mem_cons_self)
    · exact ih (fun j m => used j (List.mem_cons_of_mem _ m)) b tail

theorem SupplyBlock.permitted {j e}
    (w : Workspace l f i text) (arch : f.isa = .x86_64)
    (ok : l.Correct i (.write h total)) (sizes : Buffers l i a)
    (run : SupplyBlock base p calls g l f i a j s e t) :
    e.childKey.Permitted l f text := by
  rw [run.key]
  cases j with
  | iv => exact ⟨Borrow.field w ok .wireIV,Touch.Allowed.calleeLink w arch⟩
  | plain => exact ⟨Borrow.segment w sizes .plain,Touch.Allowed.calleeLink w arch⟩
  | masked => exact ⟨Borrow.segment w sizes .masked,Touch.Allowed.calleeLink w arch⟩
  | sealedBody => exact ⟨Borrow.segment w sizes .sealedBody,Touch.Allowed.calleeLink w arch⟩

end Discv5.PacketEncode.X86_64
