import ImportedProofs.Secp256k1Sign.WhoIdleX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)

set_option maxRecDepth 48000
set_option maxHeartbeats 2400000


structure Opening (a : Authority) (l : LinkLayout) (s : Cpu) (i : Input) : Prop where
  start : Launch a l s i
  valid : i.layout.Valid i.send
  input : i.Valid
  outside : ∀ q, held i q ∨ i.layout.actions.Contains q →
      48 ≤ (q - savedBase s).toNat ∧ 8 ≤ (q - (s.regs.rsp - 64)).toNat ∧
      ¬(RequestFind.X86_64.stack (toLookup l s)).Contains q
  initial : ∀ q, held i q ∨ i.layout.actions.Contains q → (byteView s.mem).read8 q = i.mem.read8 q
  exitOK : canonical (s.rip + 593) = true

structure Arrived (a : Authority) (l : LinkLayout) (s : Cpu) (i : Input)
    (t : Cpu) (xs : List RequestFind.X86_64.Access) : Prop where
  run : Lookup.Ran a (target l s.rip .findRequest) (s.regs.rsp - 64) (s.rip + 29)
      i (toLookup l s) t xs
  check : Decision s.rip i t (dispatch l i t)
  gate : Gate s i (dispatch l i t)
  kept : ∀ q, held i q ∨ i.layout.actions.Contains q →
    (byteView (dispatch l i t).mem).read8 q = i.mem.read8 q

variable {a b : Authority}
    {l : LinkLayout} {s u t z : Cpu} {i k : Input} {xs : List RequestFind.X86_64.Access}

theorem Opening.arrive (h : Opening a l s i)
    (run : Lookup.Ran a (target l s.rip .findRequest) (s.regs.rsp - 64) (s.rip + 29)
      i (toLookup l s) t xs)
    (check : Decision s.rip i t (dispatch l i t)) :
    Arrived a l s i t xs := by
  exact ⟨run,check,h.start.gate run check,h.start.preserve run check h.outside h.initial⟩

theorem Opening.pair (left : Opening a l s i) (right : Opening b l u k)
    (pc : s.rip = u.rip) (stack : s.regs.rsp = u.regs.rsp) (pub : SearchPublic i k) :
    ∃ t z xs, Arrived a l s i t xs ∧ Arrived b l u k z xs ∧
      xs.length ≤ 4053 ∧ (dispatch l i t).rip = (dispatch l k z).rip := by
  obtain ⟨t,z,xs,one,two,c,d,same⟩ :=
    left.start.pair right.start pc stack pub left.exitOK left.valid.state.1
  exact ⟨t,z,xs,left.arrive one c,right.arrive two d,one.bound,same⟩

end Discv5.OnWhoareyou.X86_64
