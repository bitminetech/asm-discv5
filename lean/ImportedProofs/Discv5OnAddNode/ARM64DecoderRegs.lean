import ImportedProofs.Discv5OnAddNode.ARM64CopyTrace

namespace Discv5.OnAddNode.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {s : State} {images : Binding} {t : State}
    {e : Entry l s images} {f : Entry l t images}
    {ba bb : List Copy.ARM64.Observation} {ea eb : List InstructionObservation} {u w : State}

private theorem project_write (x : State) (r : Reg) (v : Address) :
    CPUProjection (x.writeReg64 r v) = (CPUProjection x).writeReg64 r v := by cases r <;> rfl

private theorem project_reg (x : State) (w : Width) (r : Reg) (v : Address) :
    CPUProjection (x.writeReg w r v) = (CPUProjection x).writeReg w r v := by
  cases w <;> cases r <;> rfl

private theorem project_mem (x : State) (m : Memory) : CPUProjection (x.setMem m) = CPUProjection x := rfl

private theorem project_pc (x : State) (p : Address) :
    CPUProjection (x.setPC p) = (CPUProjection x).setPC p := rfl

private theorem project_pstate (x : State) (p) :
    CPUProjection (x.setPState p) = (CPUProjection x).setPState p := rfl

private theorem project_advance (x : State) :
    CPUProjection x.advancePC = (CPUProjection x).advancePC := rfl

private theorem reg_eq (regs : CPUProjection s = CPUProjection t) (r : Reg) :
    s.readReg64 r = t.readReg64 r := by
  have h := congrArg (fun x => x.readReg64 r) regs
  exact h

open Discv5.Bucket.ARM64 (pushed stack)

private theorem prepare_regs (l : Layout) (regs : CPUProjection s = CPUProjection t) :
    CPUProjection (handoff l s.pc (checked l s)) = CPUProjection (handoff l t.pc (checked l t)) := by
  have pc : s.pc = t.pc := by have h := congrArg State.pc regs; exact h
  have sp : s.sp = t.sp := by have h := congrArg State.sp regs; exact h
  have push : CPUProjection (pushed s 6) = CPUProjection (pushed t 6) := by
    simp only [pushed,stack,project_pc,project_write,project_mem,regs,sp,pc]
  simp only [handoff,checked,guarded,project_pc,project_write,project_pstate,project_mem,reg_eq push,push,pc]

private theorem invoke_regs (l : Layout) (base : Address) (regs : CPUProjection s = CPUProjection t) :
    CPUProjection (invoke l base s) = CPUProjection (invoke l base t) := by
  simp only [invoke,project_pc,project_write,project_mem,regs]

namespace Paired
open Discv5.Copy.ARM64
open Discv5.Zero.ARM64 (Within)

def BytesAgree (s t : State) (n : Nat) :=
  ∀ i < n, s.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i) =
    t.mem.read8 (t.readReg64 .x1 + BitVec.ofNat 64 i)

variable {base stop : Address} {n k : Nat}

private theorem next_read (h : Copy.ARM64.Cursor base stop s (k+n)) {i : Nat} (hi : i < n) :
    (s.mem.writeBytes (s.readReg64 .x0) (readBytes s.mem (s.readReg64 .x1) k)).read8
      (s.readReg64 .x1 + BitVec.ofNat 64 k + BitVec.ofNat 64 i) =
      s.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 (k + i)) := by
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  unfold Memory.read8
  rw [writeBytes_outside]
  rw [readBytes_length]
  intro hit
  exact h.buffersSeparate _ ⟨k + i,by omega,rfl⟩ (Within.prefix hit (by omega))

private theorem word (h : Copy.ARM64.Cursor base stop s (8+n)) (g : Copy.ARM64.Cursor base stop t (8+n))
    (regs : CPUProjection s = CPUProjection t) (data : BytesAgree s t (8+n)) :
    CPUProjection (afterWord base s) = CPUProjection (afterWord base t) ∧
      BytesAgree (afterWord base s) (afterWord base t) n := by
  constructor
  · have value : s.mem.read64 (s.readReg64 .x1) = t.mem.read64 (t.readReg64 .x1) := by
      unfold Memory.read64
      rw [data 0 (by omega),data 1 (by omega),data 2 (by omega),data 3 (by omega),data 4 (by omega),data 5 (by omega),data 6 (by omega),data 7 (by omega)]
    have mem (x : State) : ((compared x).setPC (base+8)).mem = x.mem := rfl
    have src (x : State) : ((compared x).setPC (base+8)).readReg64 .x1 = x.readReg64 .x1 := rfl
    have dst (x : State) : (Copy.ARM64.loadedWord ((compared x).setPC (base+8))).readReg64 .x0 = x.readReg64 .x0 := rfl
    have len (x : State) (m : Memory) :
        (stored (Copy.ARM64.loadedWord ((compared x).setPC (base+8))) 8 m).readReg64 .x2 = x.readReg64 .x2 := rfl
    simp only [afterWord,consumed,len]
    simp only [stored,dst]
    simp only [Copy.ARM64.loadedWord,mem,src,value]
    simp only [compared,project_pc,project_write,project_reg,project_advance,project_pstate,
      project_mem,reg_eq regs,regs]
  · intro i hi
    exact (next_read h hi).trans ((data (8 + i) (by omega)).trans (next_read g hi).symm)

private theorem byte (h : Copy.ARM64.Cursor base stop s (1+n)) (g : Copy.ARM64.Cursor base stop t (1+n))
    (regs : CPUProjection s = CPUProjection t) (data : BytesAgree s t (1+n)) :
    CPUProjection (afterByte base s) = CPUProjection (afterByte base t) ∧
      BytesAgree (afterByte base s) (afterByte base t) n := by
  constructor
  · have value : s.mem.read8 (s.readReg64 .x1) = t.mem.read8 (t.readReg64 .x1) := by
      simpa using data 0 (by omega)
    have mem (x : State) : x.advancePC.mem = x.mem := rfl
    have src (x : State) : x.advancePC.readReg64 .x1 = x.readReg64 .x1 := rfl
    have dst (x : State) : (loadedByte x.advancePC).readReg64 .x0 = x.readReg64 .x0 := rfl
    have len (x : State) (m : Memory) :
        (stored (loadedByte x.advancePC) 1 m).readReg64 .x2 = x.readReg64 .x2 := rfl
    simp only [afterByte,consumed,len]
    simp only [stored,dst]
    simp only [loadedByte,mem,src,value]
    simp only [project_pc,project_write,project_reg,project_advance,project_mem,reg_eq regs,regs]
  · intro i hi
    exact (next_read h hi).trans ((data (1 + i) (by omega)).trans (next_read g hi).symm)

private def PairedReturn (base stop : Address) (s t : State) :=
  ∃ u w left right, Copy.ARM64.Replay base stop s left u ∧ Copy.ARM64.Replay base stop t right w ∧
    u.pc = s.readReg64 .lr ∧ w.pc = t.readReg64 .lr ∧ CPUProjection u = CPUProjection w

private theorem step_back {x y : State} {a b}
    (ha : Copy.ARM64.Replay base stop s a x) (hb : Copy.ARM64.Replay base stop t b y)
    (left : kept x = kept s) (right : kept y = kept t)
    (tail : PairedReturn base stop x y) : PairedReturn base stop s t := by
  obtain ⟨u,w,_,_,pa,pb,ra,rb,same⟩ := tail
  exact ⟨u,w,_,_,replay_append ha pa,replay_append hb pb,ra.trans (kept_link left),
    rb.trans (kept_link right),same⟩

private theorem bytes (h : Copy.ARM64.Cursor base stop s n) (g : Copy.ARM64.Cursor base stop t n)
    (pc : s.pc = base+24) (pc' : t.pc = base+24)
    (regs : CPUProjection s = CPUProjection t) (data : BytesAgree s t n) : PairedReturn base stop s t := by
  induction n generalizing s t with
  | zero =>
    refine ⟨_,_,_,_,(byteFinish h pc).1,(byteFinish g pc').1,rfl,rfl,?_⟩
    simp only [project_pc,regs,reg_eq regs]
  | succ n ih =>
    rw [Nat.add_comm n 1] at h g data
    obtain ⟨a,h',left⟩ := byteRound h pc
    obtain ⟨b,g',right⟩ := byteRound g pc'
    obtain ⟨next,rest⟩ := byte h g regs data
    exact step_back a b left right (ih h' g' rfl rfl next rest)

private theorem words (q r : Nat) (small : r < 8)
    (h : Copy.ARM64.Cursor base stop s (8*q+r)) (g : Copy.ARM64.Cursor base stop t (8*q+r))
    (pc : s.pc = base) (pc' : t.pc = base)
    (regs : CPUProjection s = CPUProjection t) (data : BytesAgree s t (8*q+r)) :
    PairedReturn base stop s t := by
  induction q generalizing s t with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add] at h g data
    obtain ⟨a,h',left⟩ := wordFinish h pc small
    obtain ⟨b,g',right⟩ := wordFinish g pc' small
    refine step_back a b left right (bytes h' g' rfl rfl ?_ data)
    simp only [compared,project_pc,project_pstate,project_advance,regs,reg_eq regs]
  | succ q ih =>
    rw [show 8*(q+1)+r = 8+(8*q+r) by omega] at h g data
    obtain ⟨a,h',left⟩ := wordRound h pc
    obtain ⟨b,g',right⟩ := wordRound g pc'
    obtain ⟨next,rest⟩ := word h g regs data
    exact step_back a b left right (ih h' g' rfl rfl next rest)

theorem same_return {base stop : Address} {s u v : State} {events other}
    (path : Copy.ARM64.Replay base stop s events u) (ret : u.pc = stop)
    (alt : Copy.ARM64.Replay base stop s other v) (back : v.pc = stop) : u = v := by
  induction path generalizing v other with
  | done =>
    cases alt with
    | done => rfl
    | next _ pre _ _ => exact False.elim (pre ret)
  | next _ pre fetch _ ih =>
    cases alt with
    | done => exact False.elim (pre back)
    | next _ _ fetch' tail =>
      cases Option.some.inj (fetch.symm.trans fetch')
      exact ih ret tail back


theorem copied_regs {s t u w : State} {n : Nat}
    (h : Copy.ARM64.Cursor base stop s n) (g : Copy.ARM64.Cursor base stop t n)
    (pc : s.pc = base) (pc' : t.pc = base)
    (regs : CPUProjection s = CPUProjection t) (data : BytesAgree s t n)
    (a : Copy.ARM64.Replay base stop s ba u) (b : Copy.ARM64.Replay base stop t bb w)
    (ra : u.pc = stop) (rb : w.pc = stop) (sa : s.readReg64 .lr = stop) (sb : t.readReg64 .lr = stop) :
    CPUProjection u = CPUProjection w := by
  have split : n = 8*(n/8)+n%8 := by omega
  rw [split] at h g data
  obtain ⟨x,y,_,_,left,right,ret,ret',same⟩ := words _ _ (by omega) h g pc pc' regs data
  rw [same_return a ra left (ret.trans sa),same_return b rb right (ret'.trans sb)]
  exact same

end Paired

theorem copy_input (a : Front e ba ea u) (b : Front f bb eb w) :
    Paired.BytesAgree a.a b.a l.wire.size := by
  intro i hi
  rw [a.copySite.src,b.copySite.src]
  have observed := a.copySite.event.trans b.copySite.event.symm
  have atByte := congrArg (fun xs => xs[i]?) observed
  simpa [observeBytes,List.getElem?_range,hi] using atByte

theorem decoder_regs (a : Front e ba ea u) (b : Front f bb eb w)
    (regs : CPUProjection s = CPUProjection t) :
    CPUProjection a.decoder.cpu = CPUProjection b.decoder.cpu := by
  have pc : s.pc = t.pc := by have h := congrArg State.pc regs; exact h
  have initial : CPUProjection a.a = CPUProjection b.a := by
    rw [a.setup,b.setup]
    exact prepare_regs l regs
  have start : b.a.pc = a.a.pc := by rw [a.copySite.pc,b.copySite.pc,pc]
  have link : Copy.ARM64.continuation b.a = Copy.ARM64.continuation a.a := by
    unfold Copy.ARM64.continuation
    rw [a.copySite.ret,b.copySite.ret,pc]
  have ca := a.copyEntry.cursor
  have cb := b.copyEntry.cursor
  have done := b.copied.1
  have ra := a.copied.2.1
  have rb := b.copied.2.1
  rw [start,link] at cb done
  rw [link] at rb
  rw [Copy.ARM64.size,a.copySite.len,Layout.lengthWord,Layout.source_count e.valid] at ca
  rw [Copy.ARM64.size,b.copySite.len,Layout.lengthWord,Layout.source_count f.valid] at cb
  have final := Paired.copied_regs ca cb rfl start initial (copy_input a b) a.copied.1 done ra rb rfl link
  rw [a.cpuAt,b.cpuAt,a.activation,b.activation,pc]
  exact invoke_regs l t.pc final

end Discv5.OnAddNode.ARM64
