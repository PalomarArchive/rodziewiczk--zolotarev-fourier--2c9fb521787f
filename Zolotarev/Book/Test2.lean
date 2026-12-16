module
public import Zolotarev.Book.Polynomials
public import Zolotarev.Book.Cone
@[expose] public section

namespace Zolotarev.Book

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem test2 : (Pascal.test 8 3 prelim.1 &&
    Pascal.test 8 2 prelim.2.1 && Pascal.test 10 6 prelim.2.2.1 &&
    Pascal.test 12 9 prelim.2.2.2) = true := by
  decide +kernel

end Zolotarev.Book
