import Proofs.Discv5HandleMessageX86_64Link
import ImportedProofs.Discv5HandleMessage.X86_64DecodeRun

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 380000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

open Crypto.Baseline (Authority)
open Rlp.Baseline (Event SafeTrace)
open OnPong.X86_64 (Returned)
variable {m : Arm64.Memory} {pl : Rlp.Baseline.Placement} {auth : Authority} {d : SendMessage.Input}
  {size : RLPDecode.Site.admits .message body}


open PacketEncode (SameBytes)

def decodePC (pl : Rlp.Baseline.Placement) := pl.code.base + BitVec.ofNat 64 (Rlp.X86_64.routine .decode).offset

def decodeCall (base dest : Address) (s : Cpu) :=
  (s.push .q (sitePC base 27)).setRip dest

private theorem x86_data {n : Mem} (v : l.Valid d) (small : body.size ≤ 1279)
    (prior : SameBytes (staged l m body) (byteView n) l.scratch) :
    Prepared l m body n.read := by
  have data := prepared_of_stores v small prior
  exact ⟨fun k hk => data.input k hk,fun k hk => data.output k hk⟩

theorem hold_link (v : l.Valid d) (n : Mem) (addr back : Address)
    (outside : ∀ j < 8, ¬ProtectedByte l (addr+BitVec.ofNat 64 j)) :
    Retained l (byteView n) (byteView (n.writeSize .q addr back)) := by
  apply retained_of_bytes v
  intro z hit
  apply Bucket.X86_64.writeN_outside n addr z back 8
  rintro k hk rfl
  exact outside k hk hit

private theorem decode_entry {dest : Address} (target : dest = decodePC pl)
    (v : l.Valid d) (small : body.size ≤ 1279)
    (space : DecoderSpace l pl auth)
    (next : Cursor initial 26 s)
    (agree : SameBytes (staged l m body) (byteView s.mem) l.scratch)
    (a : s.regs.rdi = (encodedArea l).base)
    (b : s.regs.rsi = (OnPong.itemsArea l).base)
    (back : pl.returnAddress = sitePC initial.rip 27)
    (mapping : ParserMapping pl (decodeCall initial.rip dest s))
    (direction : s.flags.df = false)
    (align : (s.regs.rsp-8#64).toNat % 16 = 8)
    (top : (s.regs.rsp-8#64).toNat + 8 = pl.stack.base.toNat + 56)
    (link : pl.callerLink.base = s.regs.rsp-8#64)
    (sep : ∀ j < 8, ¬l.scratch.Contains (s.regs.rsp-8#64+BitVec.ofNat 64 j))
    (outside : ∀ j < 8, ¬ProtectedByte l (s.regs.rsp-8#64+BitVec.ofNat 64 j))
    (scratch : ∀ q, l.scratch.Contains q → canonical q = true) :
    let u := decodeCall initial.rip dest s
    Retained l (byteView s.mem) (byteView u.mem) ∧ Prepared l m body u.mem.read ∧
      Rlp.Baseline.Entry RLPDecode.X86.target .decode (decoder l body size).call pl auth u := by
  let u := decodeCall initial.rip dest s
  have same := move_preserves initial.rip 27 agree sep
  have mem : (moveCall initial.rip 27 s).mem = u.mem := rfl
  rw [mem] at same
  have data := x86_data v small same
  have saved := hold_link v s.mem _ (sitePC initial.rip 27) outside
  have ret : u.mem.readSize .q u.regs.rsp = pl.returnAddress := by
    rw [back]
    exact Bucket.X86_64.read_write_word s.mem (s.regs.rsp-8#64) _
  have entered := parser_entry (s := u) v size space mapping data target next.live direction a b align top link ret scratch
  exact ⟨saved,data,entered⟩

private theorem rdi_stack (s : Cpu) (v pc : Address) :
    (movePC s .rdi v pc).regs.rsp = s.regs.rsp := rfl

private theorem rsi_stack (s : Cpu) (v pc : Address) :
    (movePC s .rsi v pc).regs.rsp = s.regs.rsp := rfl

private theorem enter_platform (base : Address) (l : Layout) (s : Cpu) :
    (enterState base l s).regs.rsp = s.regs.rsp ∧ (enterState base l s).flags.df = s.flags.df :=
  by
    constructor
    · simp only [enterState,itemsState,itemsCapacityState,decodeArgsState,rdi_stack,putWord,rsi_stack]
    · rfl

theorem decode_call {dest : Address} (target : dest = decodePC pl)
    (v : l.Valid d) (small : body.size ≤ 1279)
    (prior : SameBytes (copied l m body) (byteView s.mem) l.scratch)
    (space : DecoderSpace l pl auth)
    (entry : SaveEntry initial) (cur : Cursor initial 23 s)
    (work : s.regs.r15 = l.scratch.base)
    (ptr : s.regs.r12 = (encodedArea l).base)
    (free : CodeFree initial (OnPong.itemsArea l).base)
    (linked : DecoderLinked initial.rip (enterState initial.rip l s).mem dest)
    (back : pl.returnAddress = sitePC initial.rip 27)
    (allowed : canonical dest = true)
    (mapping : ParserMapping pl (decodeCall initial.rip dest (enterState initial.rip l s)))
    (direction : s.flags.df = false)
    (align : (s.regs.rsp-8#64).toNat % 16 = 8)
    (top : (s.regs.rsp-8#64).toNat + 8 = pl.stack.base.toNat + 56)
    (link : pl.callerLink.base = s.regs.rsp-8#64)
    (sep : ∀ j < 8, ¬l.scratch.Contains (s.regs.rsp-8#64+BitVec.ofNat 64 j))
    (outside : ∀ j < 8, ¬ProtectedByte l (s.regs.rsp-8#64+BitVec.ofNat 64 j))
    (scratch : ∀ q, l.scratch.Contains q → canonical q = true) :
    let u := decodeCall initial.rip dest (enterState initial.rip l s)
    ∃ trace, Replay initial.rip (continuation initial) s trace u ∧ trace.length ≤ 8 ∧
      trace = enterTrace initial.rip l ++ [⟨sitePC initial.rip 26,5,none,some (s.regs.rsp-8,8)⟩] ∧
      Retained l (byteView s.mem) (byteView u.mem) ∧ Prepared l m body u.mem.read ∧
      Rlp.Baseline.Entry RLPDecode.X86.target .decode (decoder l body size).call pl auth u := by
  let t := enterState initial.rip l s
  let u := decodeCall initial.rip dest t
  obtain ⟨run,next⟩ := enter_run entry cur work free
  have jump := decoder_jump (parser := dest) entry next linked allowed
  have hold := enter_hold (base := initial.rip) v work ptr
  have agree := enter_agrees initial.rip prior work ptr
  obtain ⟨a,b,_⟩ := enter_args initial.rip l s work ptr
  obtain ⟨sp,df⟩ := enter_platform initial.rip l s
  rw [← sp] at align top link sep outside
  rw [← df] at direction
  have post := decode_entry (s := t) (size := size) target v small space next agree a b back mapping
    direction align top link sep outside scratch
  have jumped : Replay initial.rip (continuation initial) t _ u := jump
  exact ⟨_,run.append jumped,by change 4 ≤ 8; decide,by rw [sp],hold.trans post.1,post.2⟩

end Discv5.HandleMessage.X86_64
