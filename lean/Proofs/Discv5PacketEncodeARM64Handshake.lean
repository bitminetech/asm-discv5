import Proofs.Discv5PacketEncodeARM64Dispatch

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

def recordCount (s : State) (n : Addr) : State :=
  (s.writeReg64 (.gpr 9) n).advancePC

def authAdded (s : State) (n : Addr) : State :=
  (s.writeReg64 (.gpr 9) (n+131#64)).advancePC

def handshakeState (base : Addr) (s : State) (n : Addr) :=
  let a := recordCount s n
  if 300#64 < n then selected a n 300 (sitePC base 148)
  else authAdded (selected a n 300 (sitePC base 26)) n

def handshakeTrace (base : Addr) (s : State) (n : Addr) : List (State × Instr) :=
  let a := recordCount s n
  let first : List (State × Instr) := [(s,.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 216))]
  let test := compareTrace a 9 300 .HI 492
  if 300#64 < n then first ++ test
  else first ++ (test ++ [(selected a n 300 (sitePC base 26),.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 131 false)])

theorem handshake_path (rel : Relocations base p calls) (start : Cursor base calls 23 s)
    {n : Addr} (readable : s.mem.canRead (s.readReg64 (.gpr 19)+216#64) 8 = true)
    (loaded : s.mem.read64 (s.readReg64 (.gpr 19)+216#64) = n) :
    Path base calls s (handshakeTrace base s n) (handshakeState base s n) ∧
    Cursor base calls (if 300#64 < n then 148 else 27) (handshakeState base s n) := by
  let a := recordCount s n
  let b := selected a n 300 (sitePC base 26)
  have ca : Cursor base calls 24 a := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have effect := Discv5.Action.ARM64.load_gpr base s 9 19 216#64 readable
  rw [loaded] at effect
  have first : Path base calls s [(s,.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 216))] a := start.more rel rfl effect (.done _)
  by_cases large : 300#64 < n
  · simp only [handshakeTrace,handshakeState,if_pos large]
    have test := compare_branch rel ca 25 148 9 300 .HI 492 true rfl rfl
      (by rw [is_higher]; exact decide_eq_true large) rfl rfl
    exact ⟨first.append test.1,test.2⟩
  simp only [handshakeTrace,handshakeState,if_neg large]
  have test := compare_branch rel ca 25 26 9 300 .HI 492 false rfl rfl
    (by rw [is_higher]; exact decide_eq_false large) rfl rfl
  have cb : Cursor base calls 26 b := test.2
  have add := Discv5.Bucket.ARM64.add_imm base b (.gpr 9) (.gpr 9) 131
  have last : Path base calls b [(b,.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 131 false)] (authAdded b n) := cb.more rel rfl add (.done _)
  refine ⟨first.append (test.1.append last),start.live,?_,start.image⟩
  change b.pc + 4#64 = _
  rw [cb.pc,sitePC,BitVec.add_assoc]; rfl

theorem handshake_result (base : Addr) (s : State) (n : Addr) :
    let t := handshakeState base s n
    t.readReg64 (.gpr 9) = (if 300#64 < n then n else n+131#64) ∧
    t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧ t.sp = s.sp ∧ t.mem = s.mem := by
  dsimp only [handshakeState]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.ARM64
