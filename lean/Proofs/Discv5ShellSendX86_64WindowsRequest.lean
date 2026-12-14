import Proofs.Discv5ShellSendX86_64WindowsDatagram
import Proofs.Discv5ShellSendX86_64WindowsArgs

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellSockaddr.X86_64 (shift_span)
open Discv5.ShellSend.X86_64.Linux (actionRegion readBytes)
open Discv5.Bucket.X86_64 (writeN_outside read_write_word read_word_unchanged)

theorem low_word (m : Mem) (a : Val) :
    (m.readSize .d a).truncate 32 = (m.readSize .q a).truncate 32 := by
  change (m.readN a 4).truncate 32 = (m.readN a 8).truncate 32
  have low (a b c d : BitVec 8) (x : BitVec 64) :
      ((((((((0#64 <<< 8) ||| d.setWidth 64) <<< 8) ||| c.setWidth 64) <<< 8) |||
        b.setWidth 64) <<< 8) ||| a.setWidth 64).truncate 32 =
      ((((((((x <<< 8) ||| d.setWidth 64) <<< 8) ||| c.setWidth 64) <<< 8) |||
        b.setWidth 64) <<< 8) ||| a.setWidth 64).truncate 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have tail : i - 8 - 8 - 8 < 8 := by omega
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, tail, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
  exact low (m.read a) (m.read (a + 1)) (m.read (a + 1 + 1))
    (m.read (a + 1 + 1 + 1)) (m.readN (a + 1 + 1 + 1 + 1) 4)

def transfer (w : Cpu) (base : Val) (api : APIs) (name : Import) : Cpu :=
  (w.push .q (returnPC base name)).setRip (api.address name)

def issuedArguments (s : Cpu) (socket : Socket) (endpoint : UDPEndpoint)
    (payload : List UInt8) : SendArguments :=
  ⟨socket.descriptor.toBitVec, s.regs.rsi + 56,
    BitVec.ofNat 32 payload.length, 0, sockaddrAddress s,
    BitVec.ofNat 32 (datagramLayout socket endpoint).length⟩

theorem transfer_stack (s w : Cpu) (api : APIs) (name : Import)
    (sp : w.regs.rsp = localSP s) :
    (transfer w s.rip api name).regs.rsp = s.regs.rsp - 240 := by
  change w.regs.rsp - 8#64 = _
  rw [sp, localSP, BitVec.sub_sub]
  rfl

theorem transfer_read (w : Cpu) (base : Val) (api : APIs) (name : Import)
    (n : Nat) (lo : 8 ≤ n) (hi : n ≤ 48) :
    let t := transfer w base api name
    t.mem.readSize .q (t.regs.rsp + BitVec.ofNat 64 n) =
      w.mem.readSize .q (w.regs.rsp + BitVec.ofNat 64 (n-8)) := by
  let a := w.regs.rsp - 8#64
  have position : w.regs.rsp + BitVec.ofNat 64 (n-8) = a + BitVec.ofNat 64 n := by
    have eq : BitVec.ofNat 64 n = BitVec.ofNat 64 8 + BitVec.ofNat 64 (n - 8) := by
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le lo]
    rw [eq, ← BitVec.add_assoc, show a + BitVec.ofNat 64 8 = w.regs.rsp from BitVec.sub_add_cancel ..]
  change (w.mem.writeN a (returnPC base name) 8).readSize .q (a + BitVec.ofNat 64 n) = _
  rw [position]
  apply read_word_unchanged
  intro i hi'
  apply writeN_outside
  intro j hj same
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at same
  have eq : BitVec.ofNat 64 (n + i) = BitVec.ofNat 64 j := by bv_omega
  have nat := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at nat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at nat
  omega

theorem native_argument_values {api g table socket endpoint payload initial w}
    (entry : ScopedEntry api g table socket (.send endpoint payload) initial)
    (p : Prepared api initial w) (length : w.regs.rax = BitVec.ofNat 64 (datagramLayout socket endpoint).length)
    (stable : Frame api initial (argumentSetup w)) :
    arguments (transfer (argumentSetup w) initial.rip api .sendto) =
      issuedArguments initial socket endpoint payload := by
  obtain ⟨rcx, rdx, r8, r9, sp, _, mem, _, _⟩ := argumentSetup_effect w p.live
  rw [← mem, p.context] at rcx
  rw [← mem, p.action, low_word] at r8
  have fd := context_word entry stable 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at fd
  have len := action_word entry stable 48 (by change 56 ≤ 56 + payload.length; omega)
  rw [fd, entry.socketEncoded.1] at rcx
  change (argumentSetup w).mem.readSize .q (initial.regs.rsi + 48) =
    initial.mem.readSize .q (initial.regs.rsi + 48) at len
  rw [len, entry.actionEncoded.2.2.1] at r8
  have dest : (argumentSetup w).mem.readSize .q ((argumentSetup w).regs.rsp + 32) =
      sockaddrAddress initial := by
    rw [mem, sp, read_write_word, p.stack]
    rfl
  have size : (argumentSetup w).mem.readSize .q ((argumentSetup w).regs.rsp + 40) =
      w.regs.rax := by
    rw [mem, sp]
    refine Eq.trans ?_ (read_write_word w.mem (w.regs.rsp + 40) w.regs.rax)
    apply read_word_unchanged
    intro i hi
    apply writeN_outside
    intro j hj eq
    rw [BitVec.add_assoc, BitVec.add_assoc] at eq
    change i < 8 at hi
    change j < 8 at hj
    bv_omega
  unfold arguments issuedArguments
  rw [low_word, show (40 : Val) = 40#64 from rfl, show (48 : Val) = 48#64 from rfl,
    transfer_read _ _ _ _ 40 (by decide) (by decide),
    transfer_read _ _ _ _ 48 (by decide) (by decide)]
  change SendArguments.mk (argumentSetup w).regs.rcx (argumentSetup w).regs.rdx
    ((argumentSetup w).regs.r8.truncate 32) ((argumentSetup w).regs.r9.truncate 32)
    ((argumentSetup w).mem.readSize .q ((argumentSetup w).regs.rsp + 32))
    (((argumentSetup w).mem.readSize .q ((argumentSetup w).regs.rsp + 40)).truncate 32) = _
  rw [rcx, rdx, p.action, r8, r9, dest, size, length]
  simp

theorem exact_request {api g table socket endpoint payload initial t}
    (entry : ScopedEntry api g table socket (.send endpoint payload) initial)
    (stable : Frame api initial t)
    (args : arguments t =
      ⟨socket.descriptor.toBitVec, initial.regs.rsi + 56,
        BitVec.ofNat 32 payload.length, 0, sockaddrAddress initial,
        BitVec.ofNat 32 (datagramLayout socket endpoint).length⟩)
    (destination : ∀ i < 32, t.mem.read (sockaddrAddress initial + BitVec.ofNat 64 i) =
      ((datagramLayout socket endpoint).byte i).toBitVec) :
    asRequest t socket = ⟨socket.descriptor, socket.identity,
      (List.range (datagramLayout socket endpoint).length).map (datagramLayout socket endpoint).byte,
      payload⟩ := by
  have count : (BitVec.ofNat 32 payload.length).toNat = payload.length := by
    have bound := entry.checkedAction.2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have destCount : (BitVec.ofNat 32 (datagramLayout socket endpoint).length).toNat =
      (datagramLayout socket endpoint).length := by
    have bound := sockaddr_length_cases socket endpoint
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have exactDestination : readBytes t.mem (sockaddrAddress initial) (datagramLayout socket endpoint).length =
      (List.range (datagramLayout socket endpoint).length).map (datagramLayout socket endpoint).byte := by
    unfold readBytes
    apply List.map_congr_left
    intro i hi
    have iBound := List.mem_range.mp hi
    have len := sockaddr_length_cases socket endpoint
    rw [destination i (by omega)]
  have exactPayload : readBytes t.mem (initial.regs.rsi + 56) payload.length = payload := by
    refine Eq.trans ?_ entry.actionEncoded.2.2.2
    unfold readBytes
    apply List.map_congr_left
    intro i hi
    have valid : (actionRegion initial (.send endpoint payload)).Valid :=
      entry.dataValid _ (by simp [inputRegions])
    have inside := shift_span valid (off := 56) (width := payload.length) (Nat.le_refl _) i (List.mem_range.mp hi)
    exact congrArg UInt8.ofBitVec (stable _ (entry.stable _ (by simp [inputRegions]) _ inside))
  simp only [asRequest, args, count, destCount, UInt64.ofBitVec_toBitVec, exactDestination]
  exact congrArg (fun bytes => Request.mk socket.descriptor socket.identity _ bytes) exactPayload

end Discv5.ShellSend.X86_64.Windows
