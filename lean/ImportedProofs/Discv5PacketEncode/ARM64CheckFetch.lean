import ImportedProofs.Discv5PacketEncode.ARM64GuardFetch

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

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (stack slot)


variable {u : State} {i' : Input}

private theorem preflight_fetches {flag n message cap : Address}
    (rel : Relocations base p calls)
    (start : Cursor base calls 16 s) (other : Cursor base calls 16 u)
    (left : s.readReg64 (.gpr 24) = flag) (right : u.readReg64 (.gpr 24) = flag)
    (one : Preflight s n message cap) (two : Preflight u n message cap)
    : fetches (preflightTrace base s n message cap) =
      fetches (preflightTrace base u n message cap) := by
  have early := auth_fetches (base := base) n (start.pc.trans other.pc.symm) left right
  cases h : authWord flag n with
  | none =>
    simp only [preflightTrace,left,right,h]
    exact early
  | some len =>
    simp only [preflightTrace,left,right,h,fetches_append]
    have first := (auth_path rel start one.readCount one.loadCount).2.pc
    have second := (auth_path rel other two.readCount two.loadCount).2.pc
    rw [left] at first
    rw [right] at second
    obtain ⟨_,_,_,_,_,_,_,_,tag⟩ := auth_preserves base s n
    obtain ⟨_,_,_,_,_,_,_,_,tag'⟩ := auth_preserves base u n
    have size := auth_value base s n one.initial (by rw [left]; exact h : authWord (s.readReg64 (.gpr 24)) n = some len)
    have size' := auth_value base u n two.initial (by rw [right]; exact h : authWord (u.readReg64 (.gpr 24)) n = some len)
    exact congrArg₂ List.append early
      (sizing_fetches message cap (first.trans second.symm) (tag.trans left) (tag'.trans right) size size')

theorem check_fetches
    (entry : Entry p calls l f i text s) (entry' : Entry p calls l f i' text u)
    (place : s.pc = u.pc)
    (flag : i.flag = i'.flag) (message : i.message.size = i'.message.size) :
    fetches (checkTrace p l s i) = fetches (checkTrace p l u i') := by
  rw [checkTrace,checkTrace,fetches_append,fetches_append]
  refine congrArg₂ List.append ?_ ?_
  · rw [flag]
    cases s; cases u; dsimp only at place; cases place
    rfl
  · obtain ⟨_,start,tag,ready⟩ := entry_path entry.entry entry.data
    obtain ⟨_,start',tag',ready'⟩ := entry_path entry'.entry entry'.data
    rw [← place] at start' ⊢
    rw [message] at ready ⊢
    exact preflight_fetches entry.entry.relocations start start' (tag.trans (congrArg UInt64.toBitVec flag)) tag' ready ready'

end Discv5.PacketEncode.ARM64
